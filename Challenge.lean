module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# A bound for the Schrijver–Seymour–Winkler ring loading constant

Problem 95a asks for bounds on the infimum of the constants that work in
the first theorem. One choice vector must work at every cut.
Each pair has nonnegative entries summing to at most one. This gives
$C_{95}\le 249/200 = 5/4-1/200$. The second theorem includes the reduction
from fractional routings to signed choices and bounds the increase on each
edge. Neither statement asserts that the constant is sharp.
-/

@[expose] public section

/-- Choose one of the two allowed real values at each position. At all cuts
the absolute difference of the sums on the two sides is at most $249/200$.
The cut after the first $k$ terms of a one-based list selects the indices
strictly below $k$ in Lean. Both endpoint cuts and the empty list are included. -/
theorem ring_loading_249_200
    (m : ℕ) (u v : Fin m → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hd : ∀ i, u i + v i ≤ 1) :
    ∃ z : Fin m → ℝ, (∀ i, z i = v i ∨ z i = -u i) ∧
      ∀ k : Fin (m + 1),
        |(∑ i : Fin m with i.val < k.val, z i) - (∑ i : Fin m with k.val ≤ i.val, z i)|
          ≤ (249 : ℝ) / 200 := by
  sorry

/-- Round all demands on a cycle simultaneously. The first arc runs along
edges $s_i,\ldots,t_i-1$ and the second arc is its complement. Preserve
each demand and use just one arc for it. Relative to the given fractional
routing, no edge load increases by more than $(249/200)D$. Here $D$ is
any nonnegative upper bound on individual demands. Different demands may
share endpoints and the given routing need not minimize the peak load. -/
theorem ring_loads_249_200
    {m n : ℕ} (s t : Fin m → Fin n) (u v : Fin m → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hst : ∀ i, s i < t i) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hcap : ∀ i, u i + v i ≤ D) :
    ∃ a b : Fin m → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧
      (∀ i, a i + b i = u i + v i) ∧ (∀ i, a i = 0 ∨ b i = 0) ∧
      ∀ e : Fin n, (∑ i, if s i ≤ e ∧ e < t i then a i else b i) ≤
        (∑ i, if s i ≤ e ∧ e < t i then u i else v i) + ((249 : ℝ) / 200) * D := by
  sorry
