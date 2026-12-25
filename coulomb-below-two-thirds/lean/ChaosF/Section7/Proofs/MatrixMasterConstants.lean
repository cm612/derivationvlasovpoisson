module
public import ChaosF.Section7.Proofs.MatrixLocalData
public import ChaosF.Section7.Proofs.ArrCollect

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory S6 S7 Classical
open scoped ENNReal

theorem matrix_sample_weaken {N : ℕ} {μ : Measure (Config N)} {G : Set (Config N)} {a b : ℝ}
    (hab : a≤b) (h : SampleGood b 1 μ G) : SampleGood a 1 μ G := by
  refine ⟨h.1,h.2.trans ?_⟩
  simp only [one_mul]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hab) (Real.rpow_nonneg (Nat.cast_nonneg _) _)))

theorem matrix_poly_bound (C D ℓ : ℝ) (m n : ℕ)
    (hC : C≤D) (hD : 0≤D) (hℓ : 1≤ℓ) (hm : m≤n) :
    C*ℓ^m≤D*ℓ^n :=
  mul_le_mul hC (pow_le_pow_right₀ hℓ hm) (by positivity) hD

theorem matrix_budget_eq (B K ℓ : ℝ) (m : ℕ) :
    400*B*(K*ℓ^m)^6*ℓ^7=400*B*K^6*ℓ^(6*m+7) := by
  calc
    _=400*B*K^6*((ℓ^m)^6*ℓ^7) := by rw [mul_pow]; ring
    _=_ := by rw [←pow_mul,←pow_add,Nat.mul_comm m 6]

theorem matrix_delete_eq (B K ℓ : ℝ) (m : ℕ) :
    B*(K*ℓ^m)^2*ℓ^2=B*K^2*ℓ^(2*m+2) := by
  calc
    _=B*K^2*((ℓ^m)^2*ℓ^2) := by rw [mul_pow]; ring
    _=_ := by rw [←pow_mul,←pow_add,Nat.mul_comm m 2]

theorem matrix_budget_bound (B K ℓ C : ℝ) (m : ℕ) (hℓ : 0≤ℓ) (hC : 400*B*K^6≤C) :
    400*B*(K*ℓ^m)^6*ℓ^7≤C*ℓ^(6*m+7) := by
  rw [matrix_budget_eq B K ℓ m]
  exact mul_le_mul_of_nonneg_right hC (pow_nonneg hℓ _)

theorem matrix_master_bounds (a Cl Ct C₀ Cp Cb Cg ℓ : ℝ)
    (m₀ mp mb mg ml mt : ℕ) (ha : 0<a) (hC₀ : 0<C₀) (hCp : 0<Cp) (hCb : 0<Cb) (hCg : 0<Cg) (hlog₁ : 1≤ℓ) :
    let K₀ := 1+C₀+Cp+Cb+Cg+|Cl|+|Ct|
    let mK := m₀+mp+mb+mg+ml+mt
    let K := K₀*ℓ^mK
    let Cbudget := 400*matrixBigK a*K₀^6
    let Cd := (2+36*(a+31)*matrixDelK)*K₀^2
    let C := K₀+Cbudget+Cd
    let m := 6*mK+7
    1≤K ∧ C₀*ℓ^m₀≤K ∧ Cp*ℓ^mp≤K ∧ Cb*ℓ^mb≤K ∧ Cb≤K ∧ Cg*ℓ^mg≤K ∧
      Cl*ℓ^ml≤K ∧ Ct*ℓ^mt≤K ∧ K≤C*ℓ^m ∧ 400*matrixBigK a*K^6*ℓ^7=Cbudget*ℓ^m ∧
      400*matrixBigK a*K^6*ℓ^7≤C*ℓ^m := by
  intro K₀ mK K Cbudget Cd C m
  have hK₀ : 1≤K₀ := by unfold K₀; linarith only [hC₀,hCp,hCb,hCg,abs_nonneg Cl,abs_nonneg Ct]
  have hK₀₀ : 0<K₀ := zero_lt_one.trans_le hK₀
  have hCbudget : 0<Cbudget := by unfold Cbudget; positivity [matrix_bigk_pos a ha]
  have hCd : 0<Cd := by unfold Cd matrixDelK; positivity
  have hC : 0<C := by unfold C; positivity
  have hK : 1≤K := one_le_mul_of_one_le_of_one_le hK₀ (one_le_pow₀ hlog₁)
  have hCcoK : C₀*ℓ^m₀≤K := matrix_poly_bound C₀ K₀ ℓ m₀ mK (by unfold K₀; linarith only [hC₀,hCp,hCb,hCg,abs_nonneg Cl,abs_nonneg Ct])
    hK₀₀.le hlog₁ (by unfold mK; omega)
  have hCpK : Cp*ℓ^mp≤K := matrix_poly_bound Cp K₀ ℓ mp mK (by unfold K₀; linarith only [hC₀,hCp,hCb,hCg,abs_nonneg Cl,abs_nonneg Ct])
    hK₀₀.le hlog₁ (by unfold mK; omega)
  have hCbK : Cb*ℓ^mb≤K := matrix_poly_bound Cb K₀ ℓ mb mK (by unfold K₀; linarith only [hC₀,hCp,hCb,hCg,abs_nonneg Cl,abs_nonneg Ct])
    hK₀₀.le hlog₁ (by unfold mK; omega)
  have hCbK' : Cb≤K := (le_mul_of_one_le_right hCb.le (one_le_pow₀ hlog₁)).trans hCbK
  have hCgK : Cg*ℓ^mg≤K := matrix_poly_bound Cg K₀ ℓ mg mK (by unfold K₀; linarith only [hC₀,hCp,hCb,hCg,abs_nonneg Cl,abs_nonneg Ct])
    hK₀₀.le hlog₁ (by unfold mK; omega)
  have hΛ₀K : Cl*ℓ^ml≤K := matrix_poly_bound Cl K₀ ℓ ml mK (by unfold K₀; linarith only [hC₀,hCp,hCb,hCg,le_abs_self Cl,abs_nonneg Ct])
    hK₀₀.le hlog₁ (by unfold mK; omega)
  have hΛK : Ct*ℓ^mt≤K := matrix_poly_bound Ct K₀ ℓ mt mK (by unfold K₀; linarith only [hC₀,hCp,hCb,hCg,le_abs_self Ct,abs_nonneg Cl])
    hK₀₀.le hlog₁ (by unfold mK; omega)
  have hKCoef : K≤C*ℓ^m := matrix_poly_bound K₀ C ℓ mK m (by unfold C; linarith only [hK₀₀,hCbudget,hCd]) hC.le hlog₁ (by unfold m; omega)
  have hBudEq : 400*matrixBigK a*K^6*ℓ^7=Cbudget*ℓ^m := by
    unfold K Cbudget m
    exact matrix_budget_eq (matrixBigK a) K₀ ℓ mK
  have hc : Cbudget≤C := (le_add_of_nonneg_left hK₀₀.le).trans (le_add_of_nonneg_right hCd.le)
  have hLpow : 0≤ℓ^m := pow_nonneg (zero_le_one.trans hlog₁) _
  have hBud : 400*matrixBigK a*K^6*ℓ^7≤C*ℓ^m :=
    matrix_budget_bound (matrixBigK a) K₀ ℓ C mK (zero_le_one.trans hlog₁) hc
  constructor
  · exact hK
  constructor
  · exact hCcoK
  constructor
  · exact hCpK
  constructor
  · exact hCbK
  constructor
  · exact hCbK'
  constructor
  · exact hCgK
  constructor
  · exact hΛ₀K
  constructor
  · exact hΛK
  constructor
  · exact hKCoef
  exact ⟨hBudEq,hBud⟩

end ChaosF.Proofs
