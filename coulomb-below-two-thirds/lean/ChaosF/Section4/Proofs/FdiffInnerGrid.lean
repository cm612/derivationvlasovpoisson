module
public import ChaosF.Section4.Proofs.PartitionLengths
public import ChaosF.Section4.Proofs.FdiffTestLift
public import ChaosF.Section4.StepDefs

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

noncomputable def fdiffObsSet (T : ℝ) (N : ℕ) : Finset ℝ :=
  (range (⌈T/((N:ℝ)^(-10:ℝ))⌉₊+1)).image (fun l : ℕ=>min T (l*(N:ℝ)^(-10:ℝ)))

theorem fdiff_obs_mem (T : ℝ) {N : ℕ} (hN : 2≤N) (hT : 0<T) (te : ℝ) (hte : te∈obsMesh T N) :
    te∈fdiffObsSet T N := by
  classical
  let d := (N:ℝ)^(-10:ℝ)
  have hd : 0<d := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _
  obtain ⟨l,rfl⟩ := hte
  let k := ⌈T/d⌉₊
  have hk : T≤(k:ℝ)*d := (div_le_iff₀ hd).mp (Nat.le_ceil _)
  by_cases hl : l≤k
  · exact mem_image.mpr ⟨l,mem_range.mpr (by change l<k+1; omega),rfl⟩
  · have hk' : k≤l := by omega
    have hkl : (k:ℝ)≤l := by exact_mod_cast hk'
    have hT' : T≤(l:ℝ)*d := hk.trans (mul_le_mul_of_nonneg_right hkl hd.le)
    refine mem_image.mpr ⟨k,mem_range.mpr (by change k<k+1; omega),?_⟩
    rw [min_eq_left hk,min_eq_left hT']

theorem fdiff_obs_card (T : ℝ) (N : ℕ) (hN : 3≤N) (hT : 0<T) (hTN : T≤N) :
    ((fdiffObsSet T N).card:ℝ)≤(N:ℝ)^12 := by
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn3 : (3:ℝ)≤N := by exact_mod_cast hN
  let d := (N:ℝ)^(-10:ℝ)
  have hd : 0<d := Real.rpow_pos_of_pos hn _
  have h1 : T/d≤(N:ℝ)^11 := by
    calc
      _ ≤ (N:ℝ)/d := div_le_div_of_nonneg_right hTN hd.le
      _ = _ := by
        unfold d
        calc
          _ = (N:ℝ)^(1:ℝ)/(N:ℝ)^(-10:ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [←Real.rpow_sub hn,show (1:ℝ)-(-10)=11 by norm_num]; norm_num
  have h2 : 1≤(N:ℝ)^11 := one_le_pow₀ (by linarith)
  calc
    _ ≤ ((⌈T/d⌉₊+1:ℕ):ℝ) := by exact_mod_cast (card_image_le.trans_eq (card_range _))
    _ ≤ (N:ℝ)^11+2 := by push_cast; linarith [(Nat.ceil_lt_add_one (div_nonneg hT.le hd.le)).le]
    _ ≤ _ := by rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_right (show (3:ℝ)≤N from hn3) (show 0≤(N:ℝ)^11 by positivity)]

/-- A fixed canonical inner step forgets the path-dependent omissions. -/
noncomputable def fdiffCanon (T : ℝ) (N : ℕ) (te : ℝ) (j : ℕ) : Step N :=
  ⟨startOf (innerLen T N) j,endOf (innerLen T N) te j,scH N,scd N,∅,0⟩

theorem fdiff_canon_time (T : ℝ) {N : ℕ} (hl : 0 < innerLen T N) (hhl : innerLen T N ≤ scH N)
    (te : ℝ) (hte : te∈Icc 0 T) (j : ℕ) (hj : j<nSteps (innerLen T N) te) :
    (fdiffCanon T N te j).InTime T := by
  have hlt : (j:ℝ)<te/innerLen T N := by
    apply (Nat.lt_ceil).mp
    exact hj
  have hjlt : (j:ℝ)*innerLen T N<te := (lt_div_iff₀ hl).mp hlt
  refine ⟨?_,?_,?_,?_⟩
  · unfold fdiffCanon startOf; positivity
  · change (j:ℝ)*innerLen T N≤min (((j:ℝ)+1)*innerLen T N) te
    apply le_min _ hjlt.le
    nlinarith
  · exact (min_le_right _ _).trans hte.2
  · change min (((j:ℝ)+1)*innerLen T N) te-(j:ℝ)*innerLen T N ≤ scH N
    have hm := min_le_left (((j:ℝ)+1)*innerLen T N) te
    linarith

theorem fdiff_obs_inTime (T : ℝ) {N : ℕ} (hN : 2≤N) (hT : 0<T) (te : ℝ) (hte : te∈fdiffObsSet T N) :
    te∈Icc 0 T := by
  obtain ⟨l,_,rfl⟩ := mem_image.mp hte
  exact ⟨le_min hT.le (by positivity),min_le_left _ _⟩

theorem fdiff_nSteps_bound (T : ℝ) (N : ℕ) (hN : 3≤N) (hT : 0<T) (hTN : T≤N)
    (hl : (scH N)/2 ≤ innerLen T N) :
    (nSteps (innerLen T N) T:ℝ)≤(N:ℝ)^3 := by
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn3 : (3:ℝ)≤N := by exact_mod_cast hN
  have hh : (N:ℝ)⁻¹ ≤ scH N := by
    rw [←Real.rpow_neg_one,scH,powScale]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [eta])
  have hlen : (1/(2*(N:ℝ))) ≤ innerLen T N := by
    calc
      _ = (N:ℝ)⁻¹/2 := by ring
      _ ≤ _ := (div_le_div_of_nonneg_right hh (by norm_num)).trans hl
  have hl0 : 0 < innerLen T N := (by positivity : 0<(1/(2*(N:ℝ)))).trans_le hlen
  have he : T/innerLen T N≤2*(N:ℝ)^2 := by
    calc
      _ ≤ (N:ℝ)/innerLen T N := div_le_div_of_nonneg_right hTN hl0.le
      _ ≤ (N:ℝ)/(1/(2*(N:ℝ))) := div_le_div_of_nonneg_left hn.le (by positivity) hlen
      _ = _ := by field_simp
  unfold nSteps
  have hceil := (Nat.ceil_lt_add_one (div_nonneg hT.le hl0.le)).le
  nlinarith [mul_le_mul_of_nonneg_right hn3 (sq_nonneg (N:ℝ))]

noncomputable def fdiffInnerGrid (T : ℝ) (N : ℕ) : Finset ((ℝ × ℕ) × Bool) :=
  (((fdiffObsSet T N).product (range (nSteps (innerLen T N) T))).product univ).filter
    (fun k=>k.1.2<nSteps (innerLen T N) k.1.1)

theorem fdiff_inner_grid_mem (T : ℝ) {N : ℕ} (hN : 2≤N) (hT : 0<T)
    (hl : 0 < innerLen T N) (te : ℝ) (hte : te∈obsMesh T N) (j : ℕ) (hj : j<nSteps (innerLen T N) te) (back : Bool) :
    ((te,j),back)∈fdiffInnerGrid T N := by
  have hte' := fdiff_obs_mem T hN hT te hte
  have ht0 := fdiff_obs_inTime T hN hT te hte'
  have hn : nSteps (innerLen T N) te≤nSteps (innerLen T N) T := Nat.ceil_mono (div_le_div_of_nonneg_right ht0.2 hl.le)
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hte',mem_range.mpr (hj.trans_le hn)⟩,mem_univ _⟩,hj⟩

theorem fdiff_inner_grid_card (T : ℝ) (N : ℕ) (hN : 3≤N) (hT : 0<T) (hTN : T≤N)
    (hl : scH N/2 ≤ innerLen T N) :
    ((fdiffInnerGrid T N).card:ℝ)≤(N:ℝ)^16 := by
  have hn : (3:ℝ)≤N := by exact_mod_cast hN
  have hcard : (fdiffInnerGrid T N).card≤(((fdiffObsSet T N).product (range (nSteps (innerLen T N) T))).product (univ : Finset Bool)).card := card_filter_le _ _
  change _≤#(((fdiffObsSet T N) ×ˢ (range (nSteps (innerLen T N) T))) ×ˢ (univ : Finset Bool)) at hcard
  rw [card_product,card_product,card_range,card_univ,Fintype.card_bool] at hcard
  have h1 : ((fdiffInnerGrid T N).card:ℝ)≤((fdiffObsSet T N).card:ℝ)*(nSteps (innerLen T N) T:ℝ)*2 := by exact_mod_cast hcard
  calc
    _ ≤ (N:ℝ)^12*(N:ℝ)^3*2 := h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul (fdiff_obs_card T N hN hT hTN) (fdiff_nSteps_bound T N hN hT hTN hl) (by positivity) (by positivity)) (by norm_num))
    _ ≤ _ := by rw [←pow_add,show 12+3=15 by norm_num,pow_succ]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
end ChaosF.Proofs
