module

public import C95

@[expose] public section

theorem ring_loading_249_200
    (m : ℕ) (u v : Fin m → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hd : ∀ i, u i + v i ≤ 1) :
    ∃ z : Fin m → ℝ, (∀ i, z i = v i ∨ z i = -u i) ∧
      ∀ k : Fin (m + 1),
        |(∑ i : Fin m with i.val < k.val, z i) - (∑ i : Fin m with k.val ≤ i.val, z i)|
          ≤ (249 : ℝ) / 200 :=
  C95.ring_loading_249_200 m u v hu hv hd

theorem ring_loads_249_200
    {m n : ℕ} (s t : Fin m → Fin n) (u v : Fin m → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hst : ∀ i, s i < t i) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hcap : ∀ i, u i + v i ≤ D) :
    ∃ a b : Fin m → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧
      (∀ i, a i + b i = u i + v i) ∧ (∀ i, a i = 0 ∨ b i = 0) ∧
      ∀ e : Fin n, (∑ i, if s i ≤ e ∧ e < t i then a i else b i) ≤
        (∑ i, if s i ≤ e ∧ e < t i then u i else v i) + ((249 : ℝ) / 200) * D :=
  C95.ring_loads_249_200 s t u v D hD hst hu hv hcap
