module

public import RieszChaos.ProofsB.Mid.MidSingularDuration

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs Set MeasureTheory
open scoped ENNReal Interval
set_option backward.isDefEq.respectTransparency false

/-- The raw (before centering in the second mark) force of TeX 1043. -/
noncomputable def midAnnulusRaw (α : ℝ) (χ : ℝ→ℝ) (c B ν : ℝ) (z z' : Phase) : Pos :=
  ((χ (‖z.1-z'.1‖/B)-χ (‖z.1-z'.1‖/c))*(1-χ (‖z.2-z'.2‖/ν))) •
    rieszKernel α (z.1-z'.1)

theorem mid_annulus_raw_bound {α c B ν : ℝ} {χ : ℝ→ℝ} (hχ : SmoothCutoff χ)
    (hc : 0<c) (hB : c≤B) (hν : 0<ν) (z z' : Phase) :
    ENNReal.ofReal ‖midAnnulusRaw α χ c B ν z z'‖ ≤
      ({z'' : Phase|c≤‖z.1-z''.1‖ ∧ ν≤‖z.2-z''.2‖} : Set Phase).indicator
        (fun z''=>ENNReal.ofReal (‖z.1-z''.1‖^(-α))) z' := by
  have hB0 : 0<B := hc.trans_le hB
  let x := ‖z.1-z'.1‖
  let v := ‖z.2-z'.2‖
  have hx : 0≤x := norm_nonneg _
  have hv : 0≤v := norm_nonneg _
  by_cases hactive : c≤x ∧ ν≤v
  · rw [indicator_of_mem hactive]
    have hx0 : 0<x := hc.trans_le hactive.1
    have hne : z.1-z'.1 ≠ 0 := norm_pos_iff.mp hx0
    have hsmall : x/B≤x/c := div_le_div_of_nonneg_left hx hc hB
    have hcut := hχ.mono (show 0≤x/B by positivity) hsmall
    have hb := hχ.mem_Icc (show 0≤x/B by positivity)
    have hcc := hχ.mem_Icc (show 0≤x/c by positivity)
    have hvv := hχ.mem_Icc (show 0≤v/ν by positivity)
    apply ENNReal.ofReal_le_ofReal
    rw [midAnnulusRaw,norm_smul,Real.norm_eq_abs,norm_rieszKernel α hne]
    change |(χ (x/B)-χ (x/c))*(1-χ (v/ν))| *x^(-α)≤x^(-α)
    rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hcut) (sub_nonneg.mpr hvv.2))]
    exact mul_le_of_le_one_left (by positivity) (mul_le_one₀ (by linarith [hb.2,hcc.1]) (by linarith [hvv.2]) (by linarith [hvv.1]))
  · rw [indicator_of_notMem hactive]
    have hzero : midAnnulusRaw α χ c B ν z z'=0 := by
      rcases not_and_or.mp hactive with h|h
      · have h1 : x/c≤1 := (div_le_iff₀ hc).mpr (by linarith)
        have h2 : x/B≤1 := (div_le_iff₀ hB0).mpr (by linarith)
        unfold midAnnulusRaw
        change ((χ (x/B)-χ (x/c))*(1-χ (v/ν))) • _=_
        rw [hχ.eq_one _ (by positivity) h1,hχ.eq_one _ (by positivity) h2,sub_self,zero_mul,zero_smul]
      · have h1 : v/ν≤1 := (div_le_iff₀ hν).mpr (by linarith)
        unfold midAnnulusRaw
        change ((χ (x/B)-χ (x/c))*(1-χ (v/ν))) • _=_
        rw [hχ.eq_one _ (by positivity) h1,sub_self,mul_zero,zero_smul]
    simp [hzero]

/-- Actual raw annular impulse, with either unit or triangular time weight.
The centered part is added separately using its first row bound. -/
theorem mid_annulus_raw_impulse {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ L₀ : ℝ,0<L₀ ∧ ∀ s∈profileTimeInterval T,∀ L : ℝ,0≤L→L≤L₀→s+L≤T+1→
      ∀ z z' : Phase,∀ c B ν : ℝ,0<c→c≤B→0<ν→∀ χ,SmoothCutoff χ →
      ∀ w : ℝ→ℝ, (∀ u∈Icc 0 L,|w u|≤1) →
      ‖∫ u in (0:ℝ)..L,w u • midAnnulusRaw α χ c B ν (Φ (s+u) s z) (Φ (s+u) s z')‖≤
        (10*2^α*c^(1-α)/ν)/(1-(2:ℝ)^(1-α)) := by
  obtain ⟨L₀,hL₀,H⟩ := mid_singular_active_integral hbase hframe
  refine ⟨L₀,hL₀,?_⟩
  intro s hs L hL hLL₀ hsL z z' c B ν hc hB hν χ hχ w hw
  let R (u : ℝ) := w u • midAnnulusRaw α χ c B ν (Φ (s+u) s z) (Φ (s+u) s z')
  let b := (Ioc 0 L).indicator (fun u=>ENNReal.ofReal ‖R u‖)
  have hb (u : ℝ) : b u≤ ({u : ℝ|u∈Icc 0 L ∧
        c≤‖(Φ (s+u) s z).1-(Φ (s+u) s z').1‖ ∧
        ν≤‖(Φ (s+u) s z).2-(Φ (s+u) s z').2‖} : Set ℝ).indicator
          (fun u=>ENNReal.ofReal (1*‖(Φ (s+u) s z).1-(Φ (s+u) s z').1‖^(-α))) u := by
    by_cases hu : u∈Ioc 0 L
    · have hu' : u∈Icc 0 L := ⟨hu.1.le,hu.2⟩
      have H' := mid_annulus_raw_bound (α:=α) hχ hc hB hν (Φ (s+u) s z) (Φ (s+u) s z')
      have hr : ‖R u‖≤‖midAnnulusRaw α χ c B ν (Φ (s+u) s z) (Φ (s+u) s z')‖ := by
        unfold R
        rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (hw u hu')
      change (Ioc 0 L).indicator (fun u=>ENNReal.ofReal ‖R u‖) u≤_
      rw [indicator_of_mem hu]
      refine (ENNReal.ofReal_le_ofReal hr).trans ?_
      by_cases ha : c≤‖(Φ (s+u) s z).1-(Φ (s+u) s z').1‖ ∧ ν≤‖(Φ (s+u) s z).2-(Φ (s+u) s z').2‖
      · have hm : u∈{u : ℝ|u∈Icc 0 L ∧
            c≤‖(Φ (s+u) s z).1-(Φ (s+u) s z').1‖ ∧
            ν≤‖(Φ (s+u) s z).2-(Φ (s+u) s z').2‖} := ⟨hu',ha⟩
        rw [indicator_of_mem hm]
        simpa [Set.indicator,ha] using H'
      · have hm : u∉{u : ℝ|u∈Icc 0 L ∧
            c≤‖(Φ (s+u) s z).1-(Φ (s+u) s z').1‖ ∧
            ν≤‖(Φ (s+u) s z).2-(Φ (s+u) s z').2‖} := fun h=>ha h.2
        rw [indicator_of_notMem hm]
        simpa [Set.indicator,ha] using H'
    · change (Ioc 0 L).indicator (fun u=>ENNReal.ofReal ‖R u‖) u≤_
      rw [indicator_of_notMem hu]
      exact bot_le
  have hI := H s hs L hL hLL₀ hsL z z' c ν 1 α hc hν zero_le_one hα b hb
  change ‖∫ u in (0:ℝ)..L,R u‖≤_
  rw [intervalIntegral.integral_of_le hL]
  have hm := norm_integral_le_lintegral_norm (μ:=volume.restrict (Ioc 0 L)) R
  have hIe : (∫⁻ u in Ioc 0 L,ENNReal.ofReal ‖R u‖)≤
      ENNReal.ofReal ((10*2^α*c^(1-α)/ν)/(1-(2:ℝ)^(1-α))) := by
    rw [←lintegral_indicator measurableSet_Ioc]
    simpa only [one_mul] using hI
  have hq : (2:ℝ)^(1-α)<1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine hm.trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hIe).trans_eq ?_)
  exact ENNReal.toReal_ofReal (by positivity)

end RieszChaos.ProofsB
