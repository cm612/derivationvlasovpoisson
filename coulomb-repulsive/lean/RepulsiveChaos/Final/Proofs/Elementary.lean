module
public import RepulsiveChaos.Setting.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
namespace RepulsiveChaos.FinalProofs
open MeasureTheory Set Filter Classical
open scoped ENNReal

theorem gronwall_integral (h : ℝ → ℝ) (τ a b : ℝ) (hc : ContinuousOn h (Icc 0 τ))
    (hnn : ∀ t ∈ Icc 0 τ, 0 ≤ h t) (hb : 0 ≤ b)
    (hineq : ∀ t ∈ Icc 0 τ, h t ≤ a+b*∫ u in Icc 0 t, h u) :
    ∀ t ∈ Icc 0 τ, h t ≤ a*Real.exp (b*t) := by
  intro t ht
  have hτ : 0 ≤ τ := ht.1.trans ht.2
  let clamp := fun x : ℝ => max 0 (min τ x)
  let H := fun x => h (clamp x)
  have hcl : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hmem (x : ℝ) : clamp x ∈ Icc 0 τ := ⟨le_max_left _ _,max_le hτ (min_le_left _ _)⟩
  have hH : Continuous H := hc.comp_continuous hcl hmem
  have heq (x : ℝ) (hx : x ∈ Icc 0 τ) : H x = h x := by
    unfold H clamp
    rw [min_eq_right hx.2,max_eq_right hx.1]
  let G := fun x : ℝ => a+b*(∫ u in 0..x,H u)
  have hG' (x : ℝ) : HasDerivAt G (b*H x) x := by
    have hd := intervalIntegral.integral_hasDerivAt_right (hH.intervalIntegrable 0 x)
      hH.stronglyMeasurable.stronglyMeasurableAtFilter hH.continuousAt
    exact (hd.const_mul b).const_add a
  have hG (x : ℝ) (hx : x ∈ Icc 0 τ) : h x ≤ G x := by
    unfold G
    rw [intervalIntegral.integral_of_le hx.1,← integral_Icc_eq_integral_Ioc]
    have he : (∫ u in Icc 0 x,H u) = ∫ u in Icc 0 x,h u :=
      setIntegral_congr_fun measurableSet_Icc (fun u hu => heq u ⟨hu.1,hu.2.trans hx.2⟩)
    rw [he]
    exact hineq x hx
  let F := fun x => G x * Real.exp (-b*x)
  have hF' (x : ℝ) : HasDerivAt F (b*H x*Real.exp (-b*x)+G x*(-b*Real.exp (-b*x))) x := by
    have hE : HasDerivAt (fun y => Real.exp (-b*y)) (-b*Real.exp (-b*x)) x := by
      simpa only [id_eq,mul_one,one_mul,mul_comm] using ((hasDerivAt_id x).const_mul (-b)).exp
    exact (hG' x).mul hE
  have haF : AntitoneOn F (Icc 0 τ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 τ) ?_ ?_ ?_
    · intro x hx
      exact (hF' x).continuousAt.continuousWithinAt
    · intro x hx
      exact (hF' x).differentiableAt.differentiableWithinAt
    · intro x hx
      have hm := interior_subset hx
      rw [(hF' x).deriv,heq x hm]
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hG x hm) hb) (Real.exp_pos (-b*x)).le
      nlinarith only [hh]
  have hf0 : F 0 = a := by simp [F,G]
  have hf := haF ⟨le_rfl,hτ⟩ ht ht.1
  rw [hf0] at hf
  change G t*Real.exp (-b*t) ≤ a at hf
  rw [show -b*t=-(b*t) by ring,Real.exp_neg,← div_eq_mul_inv] at hf
  exact (hG t ht).trans ((div_le_iff₀ (Real.exp_pos _)).mp hf)

theorem abstract_stop_bound (g : ℝ → ℝ) (T τ p a C B : ℝ) (hT : 0 ≤ T)
    (hp : 0 < p) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hg : ContinuousOn g (Icc 0 T)) (hτ : τ ∈ Icc 0 T) (hstop : τ < T → g τ = B*p)
    (hineq : ∀ t ∈ Icc 0 τ, |g t| ≤ a*p+C*∫ u in Icc 0 t, max 0 (g u))
    (hB : a*(1+C*T)*Real.exp (C*T) < B) :
    τ = T ∧ ∀ t ∈ Icc 0 T, |g t| ≤ a*(1+C*T)*Real.exp (C*T)*p := by
  let h := fun t => max 0 (g t)
  have hc : ContinuousOn h (Icc 0 τ) := continuous_max.comp_continuousOn (continuousOn_const.prodMk (hg.mono (Icc_subset_Icc_right hτ.2)))
  have hnn (t : ℝ) : 0 ≤ h t := le_max_left _ _
  have hle (t : ℝ) : h t ≤ |g t| := max_le (abs_nonneg _) (le_abs_self _)
  have hh := gronwall_integral h τ (a*p) C hc (fun t _ => hnn t) hC
    (fun t ht => (hle t).trans (hineq t ht))
  have hexp1 : 1 ≤ Real.exp (C*T) := by simpa using Real.exp_le_exp.mpr (mul_nonneg hC hT)
  have hbound (t : ℝ) (ht : t ∈ Icc 0 τ) :
      |g t| ≤ a*(1+C*T)*Real.exp (C*T)*p := by
    have hI : IntegrableOn h (Icc 0 t) volume :=
      hc.integrableOn_Icc.mono_set (Icc_subset_Icc_right ht.2)
    have hi : (∫ u in Icc 0 t,h u) ≤ ∫ _u in Icc 0 t,a*p*Real.exp (C*T) := by
      apply setIntegral_mono_on hI (integrableOn_const (by simp [Real.volume_Icc])) measurableSet_Icc
      intro u hu
      exact (hh u ⟨hu.1,hu.2.trans ht.2⟩).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hu.2.trans (ht.2.trans hτ.2)) hC))
          (mul_nonneg ha hp.le))
    have he : (∫ _u in Icc 0 t,a*p*Real.exp (C*T)) = t*(a*p*Real.exp (C*T)) := by
      simp [integral_const,measureReal_def,Real.volume_Icc,ENNReal.toReal_ofReal ht.1]
      <;> ring
    rw [he] at hi
    have htT := ht.2.trans hτ.2
    have hI' := mul_le_mul_of_nonneg_left (hi.trans (mul_le_mul_of_nonneg_right htT (by positivity))) hC
    nlinarith only [hineq t ht,hI',mul_le_mul_of_nonneg_left hexp1 (mul_nonneg ha hp.le)]
  have hτeq : τ = T := by
    by_contra! hn
    have hlt : τ < T := lt_of_le_of_ne hτ.2 hn
    have h := hbound τ ⟨hτ.1,le_rfl⟩
    rw [hstop hlt] at h
    have hh := (le_abs_self (B*p)).trans h
    nlinarith only [hh,mul_lt_mul_of_pos_right hB hp]
  exact ⟨hτeq,fun t ht => hbound t (by simpa [hτeq] using ht)⟩

theorem small_N_constants (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (N₀ : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → N < N₀ → 1 ≤ C*Real.exp (-c*likelihoodScale δ N) ∧
      ((N₀:ℝ)^3 ≤ C*(N:ℝ)^(1/6-δ/8:ℝ)) := by
  let q : ℝ := 1/6-δ/8
  let C := 1+(N₀:ℝ)^3+Real.exp (c*(N₀:ℝ)^q)
  have hC : 1 ≤ C := by unfold C; nlinarith [Real.exp_pos (c*(N₀:ℝ)^q),show 0 ≤ (N₀:ℝ)^3 by positivity]
  refine ⟨C,hC,?_⟩
  intro N hN hNN
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : 0 ≤ (N:ℝ) := by positivity
  have hNN' : (N:ℝ) ≤ N₀ := by exact_mod_cast hNN.le
  have hq : 0 ≤ q := by unfold q; linarith
  have he : Real.exp (c*likelihoodScale δ N) ≤ C := by
    unfold likelihoodScale
    have hh := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hN0 hNN' hq) hc.le)
    exact hh.trans (by unfold C; nlinarith [show 0 ≤ (N₀:ℝ)^3 by positivity])
  constructor
  · have h := mul_le_mul_of_nonneg_right he (Real.exp_pos (-c*likelihoodScale δ N)).le
    rw [← Real.exp_add,show c*likelihoodScale δ N+ -c*likelihoodScale δ N=0 by ring,Real.exp_zero] at h
    exact h
  · have hpow : 1 ≤ (N:ℝ)^q := Real.one_le_rpow hN1 hq
    exact (show (N₀:ℝ)^3 ≤ C by unfold C; linarith [Real.exp_pos (c*(N₀:ℝ)^q)]).trans (le_mul_of_one_le_right (by linarith) hpow)

theorem marginal_arith (C p N m KLm KLN tv : ℝ) (hC : 0 ≤ C) (hp : 0 ≤ p) (hm : 1 ≤ m) (hmN : m ≤ N) (n : ℕ)
    (hn : (N:ℝ)/(2*m) ≤ n) (hKL : KLN ≤ C*p) (hmul : (n:ℝ)*KLm ≤ KLN) (hK0 : 0 ≤ KLm)
    (htv : (tv/2)^2 ≤ KLm) (htv0 : 0 ≤ tv) :
    tv/2 ≤ Real.sqrt (2*C)*Real.sqrt (m*p/N) := by
  have hm0 : 0 < m := by linarith
  have hN0 : 0 < N := hm0.trans_le hmN
  have hh := (mul_le_mul_of_nonneg_right hn hK0).trans (hmul.trans hKL)
  have hh' : N*KLm ≤ C*p*(2*m) := by
    have he : N/(2*m)*KLm = N*KLm/(2*m) := by ring
    rw [he] at hh
    exact (div_le_iff₀ (by positivity : 0 < 2*m)).mp hh
  have h1 : KLm ≤ 2*C*(m*p/N) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hN0).mpr
    nlinarith only [hh']
  rw [← Real.sqrt_mul (by positivity : 0 ≤ 2*C)]
  exact (Real.le_sqrt (by positivity) (by positivity)).mpr (htv.trans h1)

theorem kl_per_particle_arith (δ C x : ℝ) (N : ℕ) (hN : 1 ≤ N) (hC : 0 ≤ C)
    (hx : x ≤ C*likelihoodScale δ N) :
    ENNReal.ofReal x/ENNReal.ofReal (N:ℝ) ≤ ENNReal.ofReal (C*(N:ℝ)^(-5/6-δ/8:ℝ)) := by
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  rw [← ENNReal.ofReal_div_of_pos hN0]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ C*likelihoodScale δ N/(N:ℝ) := div_le_div_of_nonneg_right hx hN0.le
    _ = _ := by
      unfold likelihoodScale
      rw [mul_div_assoc]
      have he : (N:ℝ)^(1/6-δ/8:ℝ)/(N:ℝ) = (N:ℝ)^((1/6-δ/8)-1:ℝ) := by
        rw [Real.rpow_sub hN0 (1/6-δ/8) 1,Real.rpow_one]
      rw [he]
      congr 2
      ring

theorem linear_core_residence_proof (T : ℝ) (hT : 0 ≤ T) :
    ∃ x v : ℝ → ℝ, 0 < x 0 ∧ v 0 = 0 ∧
      (∀ t, HasDerivAt x (v t) t ∧ HasDerivAt v (2*x t) t) ∧
      ∀ t ∈ Icc 0 T, 0 < x t ∧ x t < 1 := by
  let r := Real.sqrt 2
  have hr0 : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have hr : r*r=2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  let a := (2*(Real.exp (r*T)+1))⁻¹
  have ha : 0 < a := by unfold a; positivity
  let x := fun t : ℝ => a*(Real.exp (r*t)+Real.exp (-r*t))
  let v := fun t : ℝ => a*r*(Real.exp (r*t)-Real.exp (-r*t))
  refine ⟨x,v,by unfold x; positivity,by simp [v],?_,?_⟩
  · intro t
    have hp : HasDerivAt (fun t:ℝ => Real.exp (r*t)) (r*Real.exp (r*t)) t := by
      simpa only [id_eq,mul_one,one_mul,mul_comm] using ((hasDerivAt_id t).const_mul r).exp
    have hn : HasDerivAt (fun t:ℝ => Real.exp (-r*t)) (-r*Real.exp (-r*t)) t := by
      simpa only [id_eq,mul_one,one_mul,mul_comm] using ((hasDerivAt_id t).const_mul (-r)).exp
    constructor
    · convert (hp.add hn).const_mul a using 1
      unfold v
      ring
    · convert (hp.sub hn).const_mul (a*r) using 1
      unfold x
      calc
        _ = a*(r*r)*(Real.exp (r*t)+Real.exp (-r*t)) := by rw [hr]; ring
        _ = _ := by ring
  · intro t ht
    refine ⟨by unfold x; positivity,?_⟩
    have h1 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hr0.le)
    have h2 : Real.exp (-r*t) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr0.le) ht.1)
    have hb := mul_le_mul_of_nonneg_left (add_le_add h1 h2) ha.le
    have he : a*(Real.exp (r*T)+1)=1/2 := by
      unfold a
      field_simp [show Real.exp (r*T)+1 ≠ 0 by positivity]
    unfold x
    linarith

end RepulsiveChaos.FinalProofs
