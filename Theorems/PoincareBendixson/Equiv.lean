import Mathlib
import Theorems.PoincareBendixson.A
import Theorems.PoincareBendixson.B

/-!
# Poincaré–Bendixson: statements A and B are equivalent (Euler)

Neither direction proves the theorem: each takes the other statement as hypothesis, applies it
to the same data, and translates the conclusion.  The dictionary:
* `A.omegaLim x = {p | B.IsOmegaPoint x p}` (cluster points vs. ε-balls);
* case 3: `A`'s `(E, O)` ↔ `B`'s `Finset E` plus pointwise-covering shifted orbits; the
  α/ω-limit sets being singletons is the same as convergence, because the orbit lies in the
  compact set `Ω`.
-/

namespace TuriMath.PoincareBendixson

open Filter Topology Set

theorem omegaLim_eq (x : ℝ → ℝ × ℝ) : A.omegaLim x = {p | B.IsOmegaPoint x p} := by
  ext p
  rw [A.mem_omegaLim_iff, mapClusterPt_iff_frequently, Metric.nhds_basis_ball.forall_iff
    (fun s t hst h => h.mono fun a ha => hst ha)]
  simp only [mem_ofPred_eq, B.IsOmegaPoint, Filter.frequently_atTop, Metric.mem_ball, gt_iff_lt]

theorem tendsto_of_cluster {l : Filter ℝ} [l.NeBot] {γ : ℝ → ℝ × ℝ} {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hγ : range γ ⊆ K) {e : ℝ × ℝ}
    (h : ∀ p, MapClusterPt p l γ ↔ p = e) : Tendsto γ l (𝓝 e) :=
  hK.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall fun t => hγ ⟨t, rfl⟩)
    fun p _ hp => (h p).1 hp

theorem cluster_of_tendsto {l : Filter ℝ} [l.NeBot] {γ : ℝ → ℝ × ℝ} {e : ℝ × ℝ}
    (h : Tendsto γ l (𝓝 e)) (p : ℝ × ℝ) : MapClusterPt p l γ ↔ p = e := by
  constructor
  · intro hp
    by_contra hne
    obtain ⟨u, v, hu, hv, hpu, hev, huv⟩ := t2_separation hne
    have h1 : ∀ᶠ t in l, γ t ∈ v := h (hv.mem_nhds hev)
    have h2 : ∃ᶠ t in l, γ t ∈ u := mapClusterPt_iff_frequently.1 hp u (hu.mem_nhds hpu)
    obtain ⟨t, ht2, ht1⟩ := (h2.and_eventually h1).exists
    exact Set.disjoint_left.1 huv ht2 ht1
  · rintro rfl; exact h.mapClusterPt

theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · -- A → B: assume A, apply it to B's data and translate the conclusion.
    intro hA U F x Ω hU hF hx hΩ hne hc hsub hfin
    obtain rfl : Ω = A.omegaLim x := hΩ.trans (omegaLim_eq x).symm
    rcases hA U F x hU hF hx hne hc hsub hfin with h | h | ⟨hconn, E, O, hEfin, hE0, hO, hEq⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨hconn, hEfin.toFinset, by simpa using hE0, ?_, ?_⟩)
      · intro e he
        rw [hEq]; exact Or.inl (by simpa using he)
      · intro p hp
        rw [hEq] at hp
        rcases hp with hp | hp
        · exact Or.inl (by simpa using hp)
        · obtain ⟨γ, hγO, s, rfl⟩ := mem_iUnion₂.1 hp
          obtain ⟨hγ, e₁, he₁, e₂, he₂, hα, hω⟩ := hO γ hγO
          have hrange : range γ ⊆ A.omegaLim x := by
            rw [hEq]; intro q hq; exact Or.inr (mem_iUnion₂.2 ⟨γ, hγO, hq⟩)
          have hT : Tendsto γ atTop (𝓝 e₂) :=
            tendsto_of_cluster hc hrange fun q => by
              rw [← A.mem_omegaLim_iff, hω]; rfl
          have hT' : Tendsto γ atBot (𝓝 e₁) :=
            tendsto_of_cluster hc hrange fun q => by
              rw [← A.mem_alphaLim_iff, hα]; rfl
          refine Or.inr ⟨fun t => γ (t + s), fun t => ?_, by simp, ?_, e₂, by simpa using he₂,
            e₁, by simpa using he₁, ?_, ?_⟩
          · exact (hγ (t + s)).2.comp_add_const t s
          · rintro _ ⟨t, rfl⟩; exact hrange ⟨t + s, rfl⟩
          · exact hT.comp (tendsto_atTop_add_const_right _ s tendsto_id)
          · exact hT'.comp (tendsto_atBot_add_const_right _ s tendsto_id)
  · -- B → A: assume B, apply it to A's data and translate the conclusion.
    intro hB U F x hU hF hx hne hc hsub hfin
    rcases hB U F x (A.omegaLim x) hU hF hx (omegaLim_eq x) hne hc hsub hfin with
      h | h | ⟨hconn, E, hE0, hEΩ, hcov⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨hconn, ↑E, {γ | A.IsFullSolution F U γ ∧ range γ ⊆ A.omegaLim x ∧
        ∃ e₁ ∈ E, ∃ e₂ ∈ E, Tendsto γ atTop (𝓝 e₁) ∧ Tendsto γ atBot (𝓝 e₂)},
        E.finite_toSet, fun e he => hE0 e he, ?_, ?_⟩)
      · rintro γ ⟨hγ, -, e₁, he₁, e₂, he₂, h1, h2⟩
        refine ⟨hγ, e₂, he₂, e₁, he₁, ?_, ?_⟩
        · ext q; rw [A.mem_alphaLim_iff]; exact cluster_of_tendsto h2 q
        · ext q; rw [A.mem_omegaLim_iff]; exact cluster_of_tendsto h1 q
      · ext p
        constructor
        · intro hp
          rcases hcov p hp with h | ⟨y, hy, hy0, hr, e₁, he₁, e₂, he₂, h1, h2⟩
          · exact Or.inl h
          · exact Or.inr (mem_iUnion₂.2 ⟨y, ⟨fun t => ⟨hsub (hr ⟨t, rfl⟩), hy t⟩, hr, e₁, he₁, e₂,
              he₂, h1, h2⟩, ⟨0, hy0⟩⟩)
        · rintro (hp | hp)
          · exact hEΩ hp
          · obtain ⟨γ, ⟨-, hr, -⟩, hq⟩ := mem_iUnion₂.1 hp
            exact hr hq

end TuriMath.PoincareBendixson
