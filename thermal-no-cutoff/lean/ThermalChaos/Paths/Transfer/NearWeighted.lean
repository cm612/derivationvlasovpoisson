module
public import ThermalChaos.Paths.Transfer.NearPointwise
public import ThermalChaos.Stop.Shared.MarkedPairAssembly

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

noncomputable def closePower (g : Geometry) (N : ℕ) (x y : Position g) : ℝ :=
  if distance g x.val y.val<q N then (q N)^(1/2:ℝ)*distance g x.val y.val^(-(5/2):ℝ) else 0

theorem closePower_nonneg (g : Geometry) (N : ℕ) (x y : Position g) : 0≤closePower g N x y := by
  unfold closePower
  split
  · exact mul_nonneg (Real.rpow_nonneg (by unfold q;positivity) _) (Real.rpow_nonneg ((GreenProofs.geometry_facts_proof).2.2.2.2.2.2.2.1 g _ _).1 _)
  · exact le_rfl

theorem closePower_meas (g : Geometry) (N : ℕ) : Measurable (Function.uncurry (closePower g N)) := by
  unfold closePower Function.uncurry
  exact Measurable.ite (measurableSet_lt (force_distance_meas g) measurable_const)
    (((force_distance_meas g).pow_const _).const_mul _) measurable_const

theorem closePower_row (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0<Cρ) :
    ∃ C : ℝ,0<C ∧ ∀ ρ,probabilityDensity g Cρ ρ→∀ N : ℕ,2≤N→∀ x : Position g,
      ∫⁻ y,ENNReal.ofReal (closePower g N x y) ∂mu g ρ≤ENNReal.ofReal (C*q N) := by
  obtain ⟨C,hC,hb⟩ := StopProofs.ball_integral g hg Cρ hCρ (5/2) (by norm_num) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro ρ hρ N hN x
  have hq : 0<q N := by unfold q;positivity
  have hq2 : q N≤1/2 := by
    unfold q
    have hn : (2:ℝ)≤N := by exact_mod_cast hN
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr hn |>.trans_eq (by norm_num)
  let S := {y : Position g|distance g x.val y.val≤q N}
  let H := S.indicator (fun y=>ENNReal.ofReal (distance g x.val y.val^(-(5/2):ℝ)))
  have hS : MeasurableSet S := measurableSet_le (rowDistance_meas g x) measurable_const
  have hHm : Measurable H := (((rowDistance_meas g x).pow_const _).ennreal_ofReal).indicator hS
  calc
    _≤∫⁻ y,ENNReal.ofReal ((q N)^(1/2:ℝ))*H y ∂mu g ρ := by
      apply lintegral_mono
      intro y
      change ENNReal.ofReal (closePower g N x y)≤ENNReal.ofReal ((q N)^(1/2:ℝ))*H y
      unfold closePower H
      by_cases h : distance g x.val y.val<q N
      · rw [if_pos h,indicator_of_mem (show y∈S from h.le),←ENNReal.ofReal_mul (Real.rpow_nonneg hq.le _)]
      · rw [if_neg h,ENNReal.ofReal_zero];exact zero_le
    _≤ENNReal.ofReal ((q N)^(1/2:ℝ))*ENNReal.ofReal (C*(q N)^(3-(5/2:ℝ))) := by
      rw [lintegral_const_mul _ hHm]
      gcongr
      exact hb ρ hρ _ hq hq2 x
    _=_ := by
      rw [←ENNReal.ofReal_mul (Real.rpow_nonneg hq.le _)]
      congr 1
      rw [mul_left_comm,←Real.rpow_add hq]
      norm_num

theorem weighted_near_pair (g : Geometry) (hg : ValidGeometry g) :
    ∃ K : ℝ,0<K ∧ ∀ N : ℕ,2≤N→∀ X : Fin N→Position g, PosDistinct g X→
      ¬TwoClosePairs g X→∀ i j : Fin N,i≠j→
      (Sfun g X)^(1/2:ℝ)*nearForce g 0 (q N) (X i) (X j)≤K*closePower g N (X i) (X j) := by
  obtain ⟨K,hK,hk⟩ := force_green_norm g hg
  refine ⟨2*K,by positivity,?_⟩
  intro N hN X hdist hT i j hij
  let r := pairDist g X i j
  have hr0 : 0<r := hdist i j hij
  have hq : 0<q N := by unfold q;positivity
  have hq1 : q N≤1 := by unfold q;exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1≤N))
  by_cases hr : r<q N
  · have hS : Sfun g X=q N/r := by
      by_cases h : i<j
      · exact transfer_S_eq_of_close g N hN X hT i j h hr0 hr
      · have hji : j < i := lt_of_le_of_ne (le_of_not_gt h) hij.symm
        have he : pairDist g X j i=r := GreenProofs.gf_symm g _ _
        exact (transfer_S_eq_of_close g N hN X hT j i hji (by rw [he];exact hr0) (by rw [he];exact hr)).trans (by rw [he])
    have h1 : 1≤r^(-2:ℝ) := by
      have hh := Real.rpow_le_rpow_of_nonpos hr0 ((hr.le).trans hq1) (by norm_num : (-2:ℝ)≤0)
      simpa using hh
    have hg' : ‖gradient (green g) ((X i).val-(X j).val)‖≤2*K*r^(-2:ℝ) := by
      refine (hk _ _ hr0).trans ?_
      change K*(1+r^(-2:ℝ))≤2*K*r^(-2:ℝ)
      nlinarith [mul_le_mul_of_nonneg_left h1 hK.le]
    unfold closePower nearForce
    change (Sfun g X)^(1/2:ℝ)*(if 0≤r∧r<q N then _ else 0)≤2*K*(if r<q N then _ else 0)
    rw [if_pos ⟨hr0.le,hr⟩,if_pos hr,hS]
    refine (mul_le_mul_of_nonneg_left hg' (Real.rpow_nonneg (div_nonneg hq.le hr0.le) _)).trans_eq ?_
    rw [Real.div_rpow hq.le hr0.le,div_eq_mul_inv,←Real.rpow_neg hr0.le]
    have he : r^(-(1/2):ℝ)*r^(-2:ℝ)=r^(-(5/2):ℝ) := by rw [←Real.rpow_add hr0];norm_num
    calc
      _=2*K*((q N)^(1/2:ℝ)*(r^(-(1/2):ℝ)*r^(-2:ℝ))) := by ring
      _=_ := by rw [he];rfl
  · unfold nearForce closePower
    change _*(if 0≤r∧r<q N then _ else 0)≤2*K*(if r<q N then _ else 0)
    rw [if_neg (fun h=>hr h.2),if_neg hr,mul_zero,mul_zero]

end ThermalChaos.PathsProofs
