# Poincaré–Bendixson theorem

In a planar dynamical system, a non-empty compact ω-limit set with finitely many fixed points is a fixed point, a periodic orbit, or fixed points joined by homoclinic or heteroclinic orbits.

**Source:** Wikipedia, "Poincaré–Bendixson theorem".
**Status:** verified, Tier 3.

## What is checked

`Theorems/PoincareBendixson/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

Split into four lemma issues (#4-#7). Flow theory for C1 fields on an open set was built from scratch (own Gronwall-style continuous dependence, uniqueness, uniform local existence, global extension inside the compact omega-limit set). Section monotonicity uses our own Jordan curve theorem (Theorems/PoincareBendixson/Jordan, proved in this repo). Jordan is applied to a closed loop made of an orbit arc and a section segment. Assembly: Omega is connected without any boundedness of the orbit (a compact level set of the distance to one piece separates); a periodic orbit in Omega equals Omega by open-and-closed using 'Omega meets an open section in at most one point'; connecting orbits via finite fixed points plus connectedness of alpha/omega limits. No case of the statement was weakened.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
