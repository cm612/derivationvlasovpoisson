module
public import RieszChaos.ProofsB.InfoData.PerturbParamFamilyLip
public import RieszChaos.ProofsB.InfoData.PerturbPartition

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Finset Metric
open scoped ContDiff

/-- Rescaling bumps absorbs a fixed enlargement of the active parameter
box into the uniform background constants, with the datum unchanged. -/
theorem w1_perturb_input_scaled {M m ell : ℕ} {a : ℝ} {C : ℕ→ℝ}
    {B : Phase→ℝ} {h : Fin ell→Phase→ℝ}
    (H : W1PerturbInput M m ell a C B h) (c : ℝ) (hc : 1≤c) :
    W1PerturbInput M m ell a (fun r=>c*C r) B (fun i z=>c*h i z) := by
  refine ⟨H.M_ge,H.m_ge,H.a_pos,H.a_small,fun r=>mul_nonneg (by linarith) (H.const_nonneg r),
    H.background_reg,fun i=>contDiff_const.mul (H.bump_reg i),?_,?_⟩
  · intro r hr z
    exact (H.background_bound r hr z).trans (le_mul_of_one_le_left (H.const_nonneg r) hc)
  · intro r hr z
    have hh (i : Fin ell) : ContDiff ℝ (r : ℕ∞) (h i) := (H.bump_reg i).of_le (by exact_mod_cast hr)
    calc
      _ = ∑ i,c*‖iteratedFDeriv ℝ r (h i) z‖ := by
        apply Finset.sum_congr rfl
        intro i _
        change ‖iteratedFDeriv ℝ r (fun w=>c • h i w) z‖=_
        rw [iteratedFDeriv_const_smul_apply' (hh i).contDiffAt,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤c)]
      _ = c*(∑ i,‖iteratedFDeriv ℝ r (h i) z‖) := by rw [Finset.mul_sum]
      _ ≤ c*(C r*(m:ℝ)^(3+r)) := mul_le_mul_of_nonneg_left (H.bumps_bound r hr z) (by linarith)
      _ = _ := by ring

theorem w1_perturb_datum_scaled {ell : ℕ} (L : ℝ) (B : Phase→ℝ) (h : Fin ell→Phase→ℝ)
    (c : ℝ) (hc : c≠0) (η : ParameterSpace ell) :
    w1PerturbDatum L B (fun i z=>c*h i z) (c⁻¹ • η)=w1PerturbDatum L B h η := by
  have he : w1PerturbWeight L B (fun i z=>c*h i z) (c⁻¹ • η)=w1PerturbWeight L B h η := by
    funext z
    unfold w1PerturbWeight
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    change c⁻¹*η i*(c*h i z)=_
    field_simp
  unfold w1PerturbDatum
  rw [he]

/-- Buffered open parameter boxes, with one full amplitude of distance
between adjacent levels, measured in the Euclidean norm (independent
of the number of active parameters). -/
def w1ReserveBox (a : ℝ) (ell j : ℕ) : Set (ParameterSpace ell) :=
  {η | ∀ i,|η i|<(6-(j:ℝ))*a}

theorem w1_reserve_open (a : ℝ) (ell j : ℕ) : IsOpen (w1ReserveBox a ell j) := by
  have he : w1ReserveBox a ell j=⋂ i : Fin ell,{η : ParameterSpace ell | |η i|<(6-(j:ℝ))*a} := by
    ext η; simp [w1ReserveBox]
  rw [he]
  exact isOpen_iInter_of_finite fun i=>isOpen_lt
    (continuous_abs.comp (EuclideanSpace.proj (𝕜:=ℝ) i).continuous) continuous_const

theorem w1_reserve_antitone {a : ℝ} (ha : 0<a) (ell : ℕ) : Antitone (w1ReserveBox a ell) := by
  intro i j hij η hη k
  exact (hη k).trans_le (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (by exact_mod_cast hij) _) ha.le)

theorem w1_reserve_convex (a : ℝ) (ell j : ℕ) : Convex ℝ (w1ReserveBox a ell j) := by
  intro x hx y hy b c hb hc hbc i
  have h1 := hx i
  have h2 := hy i
  have hR : b*(6-(j:ℝ))*a+c*(6-(j:ℝ))*a=(6-(j:ℝ))*a := by
    linear_combination (a*(6-(j:ℝ)))*hbc
  change |b*x i+c*y i|<(6-(j:ℝ))*a
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul,abs_of_nonneg hb,abs_mul,abs_of_nonneg hc]
  rcases eq_or_lt_of_le hb with hbe|hbp
  · have hc1 : c=1 := by linarith
    simpa [hbe.symm,hc1] using h2
  · have h := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 hbp) (mul_le_mul_of_nonneg_left h2.le hc)
    exact h.trans_eq (by linear_combination (6-(j:ℝ))*a*hbc)

theorem w1_reserve_buffer {a : ℝ} (ha : 0<a) (ell j : ℕ) (x : ParameterSpace ell)
    (hx : x∈w1ReserveBox a ell (j+1)) : closedBall x a⊆w1ReserveBox a ell j := by
  intro y hy i
  have hd : |y i-x i|≤a := by
    have h := PiLp.norm_apply_le (p:=2) (y-x) i
    have hn : ‖y-x‖≤a := by simpa [Metric.mem_closedBall,dist_eq_norm] using hy
    exact (by simpa only [PiLp.sub_apply,Real.norm_eq_abs] using h : |y i-x i|≤‖y-x‖).trans hn
  have h := hx i
  have he : y i=(y i-x i)+x i := by ring
  rw [he]
  exact (abs_add_le _ _).trans_lt (by push_cast at h; linarith)

theorem w1_doubled_subset_reserve {a : ℝ} (ha : 0<a) (ell : ℕ) :
    doubledParameterBox a ell⊆w1ReserveBox a ell 3 := by
  intro η hη i
  exact (hη i).trans_lt (by norm_num; linarith)

end RieszChaos.ProofsB
