module
public import ChaosF.Section5.Proofs.LightFarMeshRates
public import ChaosF.Section5.Proofs.LightFarParameters

@[expose] public section
namespace ChaosF.Proofs
open Set ChaosF.S5

/-- Polynomial envelope for the top threshold, solely for counting
the number of dyadic levels. -/
theorem light_far_threshold_envelope (N : ℕ) (hN : 2≤N) : aTh N≤1 ∧ bStar' N≤2*(N:ℝ)^2 := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hp : likelihoodScale N≤(N:ℝ) := by
    unfold likelihoodScale
    nth_rw 2 [←Real.rpow_one (N:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hp0 : 0≤likelihoodScale N := (future_step_scales N hN).2.2.2.2.1.le
  have hh := (light_far_scale_floor N hN).1
  have hh0 := (inv_pos.mpr hn).trans_le hh
  have hq : charge N=(N:ℝ)⁻¹ := rfl
  have hpq : likelihoodScale N*charge N≤1 := by
    rw [hq]
    exact (mul_le_mul_of_nonneg_right hp (by positivity)).trans_eq (by field_simp)
  have hx : likelihoodScale N*charge N/scH N≤(N:ℝ) := by
    apply (div_le_iff₀ hh0).2
    have h1 := mul_le_mul_of_nonneg_left hh hn.le
    have h2 : (N:ℝ)*(N:ℝ)⁻¹=1 := by field_simp
    linarith
  have hx0 : 0≤likelihoodScale N*charge N/scH N := by rw [hq]; positivity
  have hsqrt : Real.sqrt (likelihoodScale N*charge N/scH N)≤(N:ℝ) :=
    Real.sqrt_le_iff.mpr ⟨hn.le,hx.trans (by nlinarith [mul_nonneg hn.le (sub_nonneg.mpr hn1)])⟩
  have hy : likelihoodScale N*charge N/(scH N)^2≤(N:ℝ)^2 := by
    apply (div_le_iff₀ (by positivity)).2
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hn.le) hh 2) (show 0≤(N:ℝ)^2 by positivity)
    have he : (N:ℝ)^2*((N:ℝ)⁻¹)^2=1 := by field_simp
    linarith
  refine ⟨?_,?_⟩
  · unfold aTh tStar likelihoodScale scRho scTau scH powScale
    simp only [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn,←Real.rpow_sub hn]
    rw [←Real.rpow_zero (N:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  · unfold bStar'
    nlinarith [mul_nonneg hn.le (sub_nonneg.mpr hn1)]

/-- All non-top levels satisfy the exact upper threshold cap; the
top level is used only to certify that its bad cover is empty. -/
theorem light_far_threshold_count (N : ℕ) (hN : 2≤N) (D : ℝ) (hD : 1≤D)
    (hND : 2*D≤(N:ℝ)) :
    ∃ m : ℕ,(m:ℝ)≤11*logScale N ∧
      D*bStar' N≤aTh N*2^m ∧
      (∀ j<m,aTh N*2^j≤D*bStar' N) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  obtain ⟨hh,ha⟩ := light_far_scale_floor N hN
  have ha0 : 0<aTh N := (inv_pos.mpr hn).trans_le ha
  obtain ⟨ha1,hb⟩ := light_far_threshold_envelope N hN
  by_cases ht : D*bStar' N≤aTh N
  · refine ⟨0,by have he := mid_logScale_one_le N hN; norm_num; linarith,by simpa using ht,?_⟩
    intro j hj; omega
  obtain ⟨J,hJ,hJL⟩ := mid_dyadic_count N 4 hN
  have htop : D*bStar' N≤(N:ℝ)^3 := by
    calc
      _ ≤ D*(2*(N:ℝ)^2) := mul_le_mul_of_nonneg_left hb (by linarith)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hND (show 0≤(N:ℝ)^2 by positivity)]
  have hmin : (N:ℝ)^3≤aTh N*2^J := by
    calc
      _ = (N:ℝ)⁻¹*(N:ℝ)^4 := by field_simp
      _ ≤ _ := mul_le_mul ha hJ.le (by positivity) ha0.le
  obtain ⟨m,hm,hm',hpre⟩ := mid_dyadic_up (aTh N) (D*bStar' N) ha0 (le_of_not_ge ht) J (htop.trans hmin)
  exact ⟨m,(by exact_mod_cast hm : (m:ℝ)≤J).trans (by norm_num at hJL; exact hJL),hm',fun j hj=>(hpre j hj).le⟩

/-- A global top threshold D bStar' is large enough simultaneously
for all y≥h. The sum of the two count terms is at most 2/D. -/
theorem light_far_top_count (N : ℕ) (hN : 2≤N) (y B D : ℝ) (hy : scH N≤y)
    (hD : 1≤D) (hB : D*bStar' N≤B) :
    likelihoodScale N*(1/((N:ℝ)*y*B^2)+1/((N:ℝ)*y^2*B))≤2/D := by
  obtain ⟨hh,_,_,hq,hp,_,_,_,_,_,_,_,_⟩ := future_step_scales N hN
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hy0 := hh.trans_le hy
  have hq' : charge N=1/(N:ℝ) := by simp [charge,one_div]
  have hbs : bStar' N=Real.sqrt (likelihoodScale N/((N:ℝ)*scH N))+likelihoodScale N/((N:ℝ)*(scH N)^2) := by
    unfold bStar'
    rw [hq']
    congr 1 <;> ring
  have hB0 : 0<B := (show 0<D*bStar' N by rw [hbs]; positivity).trans_le hB
  have hmin := light_far_top_exponent (N:ℝ) (scH N) (likelihoodScale N) D hn hh hp.le hD
  rw [←hbs] at hmin
  have hbs0 : 0≤D*bStar' N := by rw [hbs]; positivity
  have hx : D*likelihoodScale N≤(N:ℝ)*y*B^2 :=
    (hmin.trans (min_le_left _ _)).trans (by gcongr)
  have hy' : D*likelihoodScale N≤(N:ℝ)*y^2*B :=
    (hmin.trans (min_le_right _ _)).trans (by gcongr)
  have hD0 : 0<D := by linarith
  have hrec1 : likelihoodScale N/((N:ℝ)*y*B^2)≤1/D := by
    apply (le_div_iff₀ hD0).2
    rw [div_mul_eq_mul_div]
    exact (div_le_one (by positivity)).2 (by simpa [mul_comm] using hx)
  have hrec2 : likelihoodScale N/((N:ℝ)*y^2*B)≤1/D := by
    apply (le_div_iff₀ hD0).2
    rw [div_mul_eq_mul_div]
    exact (div_le_one (by positivity)).2 (by simpa [mul_comm] using hy')
  calc
    _ = likelihoodScale N/((N:ℝ)*y*B^2)+likelihoodScale N/((N:ℝ)*y^2*B) := by ring
    _ ≤ 1/D+1/D := add_le_add hrec1 hrec2
    _ = _ := by ring

end ChaosF.Proofs
