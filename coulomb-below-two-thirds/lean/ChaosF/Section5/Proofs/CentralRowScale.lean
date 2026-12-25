module
public import ChaosF.Section5.Proofs.CentralClipDataConcrete

@[expose] public section
namespace ChaosF.Proofs
open S5 Finset Classical

theorem central_normal_norm {ell : ℝ} (hell : 0<ell) (v : Phase) :
    ‖ell⁻¹ • v‖=‖v‖/ell := by
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hell.le),div_eq_inv_mul]

theorem central_normal_cap {N : ℕ} (a : Fin N→Fin N→Phase) {ell : ℝ} (hell : 0<ell) (i k : Fin N) :
    centralCapNorm (ell⁻¹ • a i k)=Real.sqrt (edgeD a ell i k) := by
  unfold centralCapNorm edgeD
  rw [central_normal_norm hell,←div_pow]
  let v := ‖a i k‖/ell
  change min 1 v=Real.sqrt (min 1 (v^2))
  have hv : 0≤v := by unfold v; positivity
  by_cases h : v≤1
  · rw [min_eq_right h,min_eq_right (pow_le_one₀ hv h),Real.sqrt_sq hv]
  · have h' : 1≤v := le_of_not_ge h
    rw [min_eq_left h',min_eq_left (one_le_pow₀ h'),Real.sqrt_one]

theorem central_small_sum {N : ℕ} (a : Fin N→Fin N→Phase) (tc : ℝ) (i : Fin N) :
    coefC (clipPsi tc) a i=(∑ k∈(univ.erase i).filter (fun k=>‖a i k‖≤tc),a i k,0) := by
  classical
  unfold coefC
  apply Prod.ext
  · rw [Prod.fst_sum,sum_filter]
    apply sum_congr rfl; intro k _
    by_cases hk : ‖a i k‖≤tc <;> simp [clipPsi,hk]
  · rw [Prod.snd_sum]
    apply sum_eq_zero; intro k _
    by_cases hk : ‖a i k‖≤tc <;> simp [clipPsi,hk]

theorem central_row_sum_norm {N : ℕ} (a : Fin N→Fin N→Phase) (tc : ℝ) (i : Fin N) :
    ‖(coefC (clipPsi tc) a i).1‖=‖coefC (clipPsi tc) a i‖ := by
  rw [central_small_sum a tc i]
  change ‖∑ k∈(univ.erase i).filter (fun k=>‖a i k‖≤tc),a i k‖=‖(∑ k∈(univ.erase i).filter (fun k=>‖a i k‖≤tc),a i k,(0:ℝ))‖
  let x := ∑ k∈(univ.erase i).filter (fun k=>‖a i k‖≤tc),a i k
  change ‖x‖=‖(x,(0:ℝ))‖
  rw [Prod.norm_def (x,(0:ℝ)),norm_zero,max_eq_left (norm_nonneg x)]

theorem central_row_split {N : ℕ} (a : Fin N→Fin N→Phase) (tc : ℝ) (i : Fin N) :
    (coefC (clipPsi tc) a i).1+∑ k∈edges a tc i,a i k=∑ k∈univ.erase i,a i k := by
  rw [central_small_sum a tc i]
  unfold edges
  rw [←sum_filter_add_sum_filter_not (univ.erase i) (fun k=>‖a i k‖≤tc) (a i)]
  congr 1
  congr 1
  ext k
  simp [not_le]

theorem central_row_theta_split {N : ℕ} {χ : ℝ→ℝ} (hχ : RadialCutoff χ)
    (a : Fin N→Fin N→Phase) {ell tc : ℝ} (hell : 0<ell) (htc : tc≤ell) (i : Fin N) :
    coefC (theta χ ell) a i=∑ k∈edges a tc i,theta χ 1 (ell⁻¹ • a i k) := by
  classical
  unfold coefC edges
  rw [sum_filter]
  apply sum_congr rfl
  intro k _
  have ht : theta χ ell (a i k)=theta χ 1 (ell⁻¹ • a i k) := by simp [theta]
  by_cases hk : tc<‖a i k‖
  · simpa [hk] using ht
  rw [if_neg hk,ht,theta,inv_one,one_smul,central_chic_inner hχ _]
  · norm_num
  rw [central_normal_norm hell]
  exact (div_le_one hell).2 ((le_of_not_gt hk).trans htc)

theorem central_row_phi_split {N : ℕ} {χ : ℝ→ℝ} (hχ : RadialCutoff χ)
    (a : Fin N→Fin N→Phase) {ell tc : ℝ} (hell : 0<ell) (htc : tc≤ell) (i : Fin N) :
    ell⁻¹ • (coefC (clipPhi χ ell) a i).1=
      ell⁻¹ • (coefC (clipPsi tc) a i).1+∑ k∈edges a tc i,(clipPhi χ 1 (ell⁻¹ • a i k)).1 := by
  classical
  rw [central_small_sum a tc i]
  unfold coefC edges
  rw [Prod.fst_sum,smul_sum,smul_sum,sum_filter,sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro k _
  by_cases hk : tc<‖a i k‖
  · simp [clipPhi,hk,not_le.mpr hk,smul_comm ell⁻¹]
  have hk' : ‖a i k‖≤tc := le_of_not_gt hk
  have hn : ‖ell⁻¹ • a i k‖≤1 := by rw [central_normal_norm hell]; exact (div_le_one hell).2 (hk'.trans htc)
  simp [clipPhi,hk,hk',central_chic_inner hχ _ hn]

end ChaosF.Proofs
