import Mathlib

/-!
# Poincaré–Bendixson theorem — statement B (Gauss)

Source (Wikipedia, "Poincaré–Bendixson theorem", § Theorem; Teschl, ODEs and Dynamical
Systems, Thm 7.16), quoted in TuriMath/poincare-bendixson-theorem#1:

> Given a differentiable real dynamical system defined on an open subset of the plane, every
> non-empty compact ω-limit set of an orbit, which contains only finitely many fixed points, is
> either a fixed point, a periodic orbit, or a connected set composed of a finite number of fixed
> points together with homoclinic and heteroclinic orbits connecting these.

## Mapping, source → Lean (one line each)

* "the plane" → `ℝ × ℝ` (its product topology is the usual one; only topological notions and
  `C¹` are used, so the choice of norm does not matter).
* "open subset of the plane" → `U : Set (ℝ × ℝ)`, `IsOpen U`.
* "differentiable real dynamical system on U" → the ODE `x' = F x` with
  `F : ℝ × ℝ → ℝ × ℝ`, `ContDiffOn ℝ 1 F U` (C¹ on `U`, as the issue fixes).
* "an orbit" (forward, as needed for an ω-limit) → a curve `x : ℝ → ℝ × ℝ` that for every
  `t ≥ 0` stays in `U` and has right/two-sided derivative `F (x t)` relative to `[0, ∞)`.
  Only `t ≥ 0` is used, so this is exactly a forward solution existing for all `t ≥ 0`
  (no global flow; the values for `t < 0` are irrelevant).
* "ω-limit set of the orbit" → `Ω = {p | IsOmegaPoint x p}`, where `p` is an ω-point iff for
  every `ε > 0` and every time `T` some `t ≥ T` has `dist (x t) p < ε`
  (equivalently `p = lim x(tₖ)` for some `tₖ → ∞`).
* "non-empty" → `Ω.Nonempty`; "compact" → `IsCompact Ω`; the ω-limit set lies in the phase
  space → `Ω ⊆ U`.
* "fixed point" → a zero of `F`; "contains only finitely many fixed points" →
  `{p ∈ Ω | F p = 0}.Finite`.
* "either … or … or" → a three-way `∨` (at least one case holds).
* "a fixed point" → `∃ p, F p = 0 ∧ Ω = {p}`.
* "a periodic orbit" → `Ω = Set.range y` for a full solution `y : ℝ → ℝ × ℝ` in `U`
  (`HasDerivAt y (F (y t)) t` for all `t`) with a period `T > 0` (`y (t + T) = y t`) that is
  non-constant (`y s ≠ y t` for some `s t`).
* "a connected set" → `IsConnected Ω`.
* "a finite number of fixed points" → `E : Finset (ℝ × ℝ)`, all zeros of `F`, `E ⊆ Ω`.
* "together with homoclinic and heteroclinic orbits connecting these", i.e. `Ω` is `E` plus
  such orbits → every `p ∈ Ω` is in `E` or lies on (`y 0 = p`) a full solution `y` with
  `range y ⊆ Ω` that converges to some `e₁ ∈ E` as `t → +∞` and to some `e₂ ∈ E` as
  `t → -∞` (ω- and α-limit sets are single points of `E`; homoclinic iff `e₁ = e₂`).
  Since `range y ⊆ Ω` is compact, "ω-limit set = {e₁}" is the same as convergence to `e₁`.
-/

namespace TuriMath.PoincareBendixson.B

open Filter Topology

/-- `p` is an ω-limit point of the curve `x`: at arbitrarily late times `t` the curve comes
within any distance `ε > 0` of `p`. -/
def IsOmegaPoint (x : ℝ → ℝ × ℝ) (p : ℝ × ℝ) : Prop :=
  ∀ ε > 0, ∀ T : ℝ, ∃ t ≥ T, dist (x t) p < ε

/-- Poincaré–Bendixson, statement B (elementary phrasing). -/
def Statement : Prop :=
  ∀ (U : Set (ℝ × ℝ)) (F : ℝ × ℝ → ℝ × ℝ) (x : ℝ → ℝ × ℝ) (Ω : Set (ℝ × ℝ)),
    IsOpen U → ContDiffOn ℝ 1 F U →
    (∀ t ≥ (0 : ℝ), x t ∈ U ∧ HasDerivWithinAt x (F (x t)) (Set.Ici 0) t) →
    Ω = {p | IsOmegaPoint x p} →
    Ω.Nonempty → IsCompact Ω → Ω ⊆ U → {p ∈ Ω | F p = 0}.Finite →
      -- a fixed point
      (∃ p, F p = 0 ∧ Ω = {p}) ∨
      -- a periodic orbit
      (∃ y : ℝ → ℝ × ℝ, (∀ t, y t ∈ U ∧ HasDerivAt y (F (y t)) t) ∧
          (∃ T > (0 : ℝ), ∀ t, y (t + T) = y t) ∧ (∃ s t, y s ≠ y t) ∧
          Ω = Set.range y) ∨
      -- finitely many fixed points joined by homoclinic / heteroclinic orbits
      (IsConnected Ω ∧
        ∃ E : Finset (ℝ × ℝ), (∀ e ∈ E, F e = 0) ∧ (↑E : Set (ℝ × ℝ)) ⊆ Ω ∧
          ∀ p ∈ Ω, p ∈ E ∨
            ∃ y : ℝ → ℝ × ℝ, (∀ t, HasDerivAt y (F (y t)) t) ∧ y 0 = p ∧
              Set.range y ⊆ Ω ∧
              ∃ e₁ ∈ E, ∃ e₂ ∈ E, Tendsto y atTop (𝓝 e₁) ∧ Tendsto y atBot (𝓝 e₂))

/-! ## Sanity section: the hypotheses can all hold at once, and concrete cases -/

/-- The ω-limit set of a constant curve is that single point. -/
lemma omega_const (c : ℝ × ℝ) : {p | IsOmegaPoint (fun _ => c) p} = {c} := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, IsOmegaPoint]
  constructor
  · intro h
    by_contra hne
    obtain ⟨t, -, ht⟩ := h (dist c p) (dist_pos.mpr (Ne.symm hne)) 0
    exact lt_irrefl _ ht
  · rintro rfl ε hε T
    exact ⟨T, le_rfl, by simpa using hε⟩

/-- Concrete case 1: `F ≡ 0` on the whole plane, `x ≡ (0,0)`. All hypotheses hold together,
and the first alternative ("a fixed point") is true. -/
example :
    let U : Set (ℝ × ℝ) := Set.univ
    let F : ℝ × ℝ → ℝ × ℝ := fun _ => 0
    let x : ℝ → ℝ × ℝ := fun _ => 0
    let Ω : Set (ℝ × ℝ) := {p | IsOmegaPoint x p}
    IsOpen U ∧ ContDiffOn ℝ 1 F U ∧
    (∀ t ≥ (0 : ℝ), x t ∈ U ∧ HasDerivWithinAt x (F (x t)) (Set.Ici 0) t) ∧
    Ω.Nonempty ∧ IsCompact Ω ∧ Ω ⊆ U ∧ {p ∈ Ω | F p = 0}.Finite ∧
    (∃ p, F p = 0 ∧ Ω = {p}) := by
  intro U F x Ω
  have hΩ : Ω = {0} := omega_const 0
  refine ⟨isOpen_univ, contDiffOn_const, fun t _ => ⟨trivial, hasDerivWithinAt_const _ _ _⟩,
    ?_, ?_, Set.subset_univ _, ?_, ⟨0, rfl, hΩ⟩⟩
  · rw [hΩ]; exact Set.singleton_nonempty _
  · rw [hΩ]; exact isCompact_singleton
  · rw [hΩ]; exact (Set.finite_singleton (0 : ℝ × ℝ)).subset (fun p hp => hp.1)

/-- The rotation field `F (a, b) = (-b, a)` (the system `a' = -b, b' = a`). -/
def rot (p : ℝ × ℝ) : ℝ × ℝ := (-p.2, p.1)

/-- The unit-circle solution `t ↦ (cos t, sin t)`. -/
noncomputable def circ (t : ℝ) : ℝ × ℝ := (Real.cos t, Real.sin t)

lemma circ_hasDerivAt (t : ℝ) : HasDerivAt circ (rot (circ t)) t := by
  have h := (Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t)
  simpa [rot, circ] using (show HasDerivAt circ _ t from h)

lemma rot_contDiff : ContDiff ℝ 1 rot :=
  (contDiff_snd.neg).prodMk contDiff_fst

lemma circ_continuous : Continuous circ :=
  Real.continuous_cos.prodMk Real.continuous_sin

lemma circ_periodic : Function.Periodic circ (2 * Real.pi) := by
  intro t
  simp [circ, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma circ_ne_zero (t : ℝ) : circ t ≠ 0 := by
  intro h
  have h1 : Real.cos t = 0 := congrArg Prod.fst h
  have h2 : Real.sin t = 0 := congrArg Prod.snd h
  have := Real.sin_sq_add_cos_sq t
  rw [h1, h2] at this
  norm_num at this

lemma range_circ_compact : IsCompact (Set.range circ) :=
  circ_periodic.compact_of_continuous Real.two_pi_pos.ne' circ_continuous

/-- Every point of the circle is an ω-point of the circle solution. -/
lemma range_circ_subset_omega : Set.range circ ⊆ {p | IsOmegaPoint circ p} := by
  rintro _ ⟨s, rfl⟩ ε hε T
  obtain ⟨n, hn⟩ := exists_nat_ge ((T - s) / (2 * Real.pi))
  refine ⟨s + n * (2 * Real.pi), ?_, ?_⟩
  · rw [div_le_iff₀ Real.two_pi_pos] at hn
    linarith
  · rw [circ_periodic.nat_mul n s, dist_self]; exact hε

lemma omega_circ_subset_range : {p | IsOmegaPoint circ p} ⊆ Set.range circ := by
  intro p hp
  rw [← range_circ_compact.isClosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨t, -, ht⟩ := hp ε hε 0
  exact ⟨circ t, ⟨t, rfl⟩, by rw [dist_comm]; exact ht⟩

/-- Concrete case 2: the rotation field on the whole plane and the circle solution.
All hypotheses hold together (`Ω` is the unit circle, which has no fixed points), and the
second alternative ("a periodic orbit") is true. -/
example :
    let U : Set (ℝ × ℝ) := Set.univ
    let Ω : Set (ℝ × ℝ) := {p | IsOmegaPoint circ p}
    IsOpen U ∧ ContDiffOn ℝ 1 rot U ∧
    (∀ t ≥ (0 : ℝ), circ t ∈ U ∧ HasDerivWithinAt circ (rot (circ t)) (Set.Ici 0) t) ∧
    Ω.Nonempty ∧ IsCompact Ω ∧ Ω ⊆ U ∧ {p ∈ Ω | rot p = 0}.Finite ∧
    (∃ y : ℝ → ℝ × ℝ, (∀ t, y t ∈ U ∧ HasDerivAt y (rot (y t)) t) ∧
        (∃ T > (0 : ℝ), ∀ t, y (t + T) = y t) ∧ (∃ s t, y s ≠ y t) ∧
        Ω = Set.range y) := by
  intro U Ω
  have hΩ : Ω = Set.range circ := le_antisymm omega_circ_subset_range range_circ_subset_omega
  have hnz : ∀ p ∈ Ω, rot p ≠ 0 := by
    intro p hp h
    rw [hΩ] at hp
    obtain ⟨t, rfl⟩ := hp
    apply circ_ne_zero t
    have h1 : -(circ t).2 = 0 := congrArg Prod.fst h
    have h2 : (circ t).1 = 0 := congrArg Prod.snd h
    exact Prod.ext h2 (by simpa using h1)
  refine ⟨isOpen_univ, rot_contDiff.contDiffOn,
    fun t _ => ⟨trivial, (circ_hasDerivAt t).hasDerivWithinAt⟩, ?_, ?_, Set.subset_univ _, ?_,
    ⟨circ, fun t => ⟨trivial, circ_hasDerivAt t⟩, ⟨2 * Real.pi, Real.two_pi_pos, circ_periodic⟩,
      ⟨0, Real.pi, ?_⟩, hΩ⟩⟩
  · rw [hΩ]; exact Set.range_nonempty _
  · rw [hΩ]; exact range_circ_compact
  · have : {p ∈ Ω | rot p = 0} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun p hp => hnz p hp.1 hp.2
    rw [this]; exact Set.finite_empty
  · intro h
    have := congrArg Prod.fst h
    simp [circ] at this
    norm_num at this

end TuriMath.PoincareBendixson.B
