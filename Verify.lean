module
public import C95.Main
public import Read95a
@[expose] public section
open C95

/-- Prefix form, without using the package definition of the goal. -/
theorem directly_checked (m : ℕ) (a b : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hab : ∀ i, a i + b i ≤ 1) :
    ∃ z : Fin m → ℝ, (∀ i, z i = -a i ∨ z i = b i) ∧
      ∀ k : Fin (m+1), |2 * (∑ i : Fin m with i.val < k.val, z i) - ∑ i : Fin m, z i| ≤
          (249 : ℝ)/200 := by
  obtain ⟨z,h,c⟩ := ring_loading_249_200 m a b ha hb hab
  refine ⟨z, fun i => (h i).symm, ?_⟩
  intro k
  have e := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m)) (fun i => i.val < k.val) z
  simp only [not_lt] at e
  have p := abs_le.mp (c k)
  rw [abs_le]
  constructor <;> linarith
#check directly_checked
#print axioms C95.ring_loading_249_200
#print axioms directly_checked

/-- Expanded interval sums expose every endpoint inequality and both
routing choices without the load definition or an abstract constant. -/
theorem ring_direct
    {m n : ℕ} (s t : Fin m → Fin n) (u v : Fin m → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hst : ∀ i, s i < t i) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hcap : ∀ i, u i + v i ≤ D) :
    ∃ a b : Fin m → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧
      (∀ i, a i + b i = u i + v i) ∧ (∀ i, a i = 0 ∨ b i = 0) ∧
      ∀ e : Fin n, (∑ i, if s i ≤ e ∧ e < t i then a i else b i) ≤
        (∑ i, if s i ≤ e ∧ e < t i then u i else v i) + (249 / 200) * D :=
  ring_loads_249_200 s t u v D hD hst hu hv hcap

theorem stronger_than_reference : (249:ℝ) / 200 < 459 / 368 := by norm_num

#check ring_direct
#print axioms ring_direct
#print axioms stronger_than_reference
