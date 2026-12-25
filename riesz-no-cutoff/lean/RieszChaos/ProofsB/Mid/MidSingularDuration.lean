module

public import RieszChaos.ProofsB.Mid.MidDyadicDuration

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs Set MeasureTheory
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- Integrate any annular singular contribution of magnitude M|Y|^-p,
active only when |Y|≥c and |W|≥ν. The continuous reference path supplies
measurable dyadic covers. This directly yields the raw impulse estimate
at p=2-d and the common spatial variation estimate at p=3-d. -/
theorem mid_singular_active_integral {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ L₀ : ℝ,0<L₀ ∧ ∀ s∈profileTimeInterval T,∀ L : ℝ,0≤L→L≤L₀→s+L≤T+1→
      ∀ z z' : Phase,∀ c ν M p : ℝ,0<c→0<ν→0≤M→1<p→
      ∀ b : ℝ→ℝ≥0∞,
      (∀ u, b u ≤ ({u : ℝ|u∈Icc 0 L ∧
        c≤‖(Φ (s+u) s z).1-(Φ (s+u) s z').1‖ ∧
        ν≤‖(Φ (s+u) s z).2-(Φ (s+u) s z').2‖} : Set ℝ).indicator
          (fun u=>ENNReal.ofReal (M*‖(Φ (s+u) s z).1-(Φ (s+u) s z').1‖^(-p))) u) →
      ∫⁻ u, b u ≤ ENNReal.ofReal ((10*(M*2^p)*c^(1-p)/ν)/(1-(2:ℝ)^(1-p))) := by
  obtain ⟨L₀,hL₀,H⟩ := mid_dyadic_active_integral hbase hframe
  refine ⟨L₀,hL₀,?_⟩
  intro s hs L hL hLL₀ htime z z' c ν M p hc hν hM hp b hb
  let Y (u : ℝ) := ‖(Φ (s+u) s z).1-(Φ (s+u) s z').1‖
  let W (u : ℝ) := ‖(Φ (s+u) s z).2-(Φ (s+u) s z').2‖
  let E (n : ℕ) : Set ℝ := {u|u∈Icc 0 L ∧ Y u≤c*2^n ∧ ν≤W u}
  let a (n : ℕ) (u : ℝ) := (E n).indicator (fun _=>ENNReal.ofReal ((M*2^p)*(c*2^n)^(-p))) u
  have hw (u : ℝ) (hu : u∈Icc 0 L) : s+u∈profileTimeInterval T :=
    ⟨by linarith [hs.1,hu.1],by linarith [hu.2]⟩
  have hφ (q : Phase) : ContinuousOn (fun u=>Φ (s+u) s q) (Icc 0 L) := by
    have H' : ContinuousOn (fun u=>Φ u s q) (profileTimeInterval T) :=
      fun u hu=>(hframe.characteristics.deriv u hu s hs q).continuousWithinAt
    exact H'.comp (continuous_const.add continuous_id').continuousOn (fun u hu=>hw u hu)
  have hY : ContinuousOn Y (Icc 0 L) := ((hφ z).fst.sub (hφ z').fst).norm
  have hW : ContinuousOn W (Icc 0 L) := ((hφ z).snd.sub (hφ z').snd).norm
  have hEm (n : ℕ) : MeasurableSet (E n) := by
    have h1 := hY.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a:=c*2^n))
    have h2 := hW.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a:=ν))
    have he : E n=(Icc 0 L ∩ Y ⁻¹' Iic (c*2^n)) ∩ (Icc 0 L ∩ W ⁻¹' Ici ν) := by
      ext u; simp [E]; tauto
    rw [he]
    exact (h1.inter h2).measurableSet
  have ham (n : ℕ) : AEMeasurable (a n) volume :=
    (measurable_const.indicator (hEm n)).aemeasurable
  have hmajor (u : ℝ) : b u≤∑' n, a n u := by
    apply (hb u).trans
    by_cases hactive : u∈Icc 0 L ∧ c≤Y u ∧ ν≤W u
    · have hY0 : 0<Y u := hc.trans_le hactive.2.1
      obtain ⟨n,hn₁,hn₂⟩ := exists_nat_pow_near ((le_div_iff₀ hc).mpr (by simpa using hactive.2.1)) (by norm_num : (1:ℝ)<2)
      have hn₁' : c*2^n≤Y u := by
        have hh := (le_div_iff₀ hc).mp hn₁
        linarith
      have hn₂' : Y u≤c*2^(n+1) := by
        have hh := (div_lt_iff₀ hc).mp hn₂
        linarith
      have hmem : u∈E (n+1) := ⟨hactive.1,hn₂',hactive.2.2⟩
      have hr0 : 0<c*2^(n+1) := by positivity
      have hr : c*2^(n+1)≤2*Y u := by rw [pow_succ]; linarith
      have hpow := Real.rpow_le_rpow_of_nonpos hr0 hr (show -p≤0 by linarith)
      have hpow' : (Y u)^(-p)≤2^p*(c*2^(n+1))^(-p) := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hY0.le] at hpow
        have Hmul := mul_le_mul_of_nonneg_left hpow (show 0≤(2:ℝ)^p by positivity)
        rw [←mul_assoc,←Real.rpow_add (by norm_num : (0:ℝ)<2),add_neg_cancel,Real.rpow_zero,one_mul] at Hmul
        exact Hmul
      change (Set.indicator {u : ℝ|u∈Icc 0 L ∧ c≤Y u ∧ ν≤W u}
        (fun u=>ENNReal.ofReal (M*Y u^(-p))) u)≤_
      rw [indicator_of_mem hactive]
      refine le_trans ?_ (ENNReal.le_tsum (n+1))
      change _ ≤ (E (n+1)).indicator (fun _=>ENNReal.ofReal ((M*2^p)*(c*2^(n+1))^(-p))) u
      rw [indicator_of_mem hmem]
      apply ENNReal.ofReal_le_ofReal
      exact (mul_le_mul_of_nonneg_left hpow' hM).trans_eq (by ring)
    · change (Set.indicator {u : ℝ|u∈Icc 0 L ∧ c≤Y u ∧ ν≤W u}
        (fun u=>ENNReal.ofReal (M*Y u^(-p))) u)≤_
      rw [indicator_of_notMem hactive]
      exact bot_le
  refine (lintegral_mono hmajor).trans ?_
  exact H s hs L hL hLL₀ htime z z' c ν (M*2^p) p hc hν (by positivity) hp a ham (fun _ _=>le_rfl)

end RieszChaos.ProofsB
