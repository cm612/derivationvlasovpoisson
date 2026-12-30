module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section2.Proofs.ImpUnif

/-! # Uniform second moment on partial intervals in either time direction -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory

theorem out_imp_moment (T pad Cf cf : ℝ) (hCf : 0<Cf) :
    ∃ C u₀ : ℝ, 0<C ∧ 0<u₀ ∧
    ∀ {χ ζ : ℝ → ℝ}, RadialCutoff χ → Cutoff ζ →
    ∀ {f : ℝ → Phase → ℝ}, BaseData T pad Cf cf f →
    ∀ {φ : ℝ → ℝ → Phase → Phase}, ReferenceFlow T pad f φ →
    ∀ {ε d q a c e h L : ℝ}, 0<ε → 0<d → d≤1 → 0≤q →
    a ∈ paddedWindow T pad → c ∈ paddedWindow T pad → e ∈ paddedWindow T pad →
    c≤e → e-c≤h → h≤u₀ → h≤1 → 1≤L → |Real.log d| ≤ L → ∀ z : Phase,
    ∫ w, ‖im_UI χ ζ ε d q φ a c e z w‖ ^ 2 ∂(RepulsiveChaos.markLaw f a) ≤
      C * q^2 * h * L^3 := by
  obtain ⟨B, u₀, hB, hu₀, hTM⟩ := dns_two_time_mass T pad Cf cf
  let D := 12 * RepulsiveChaos.rhoBound Cf cf * RepulsiveChaos.ballVol
  have hD : 0 ≤ D := by
    have := RepulsiveChaos.rhoBound_nonneg (cd:=cf) hCf.le
    have : 0 ≤ RepulsiveChaos.ballVol := measureReal_nonneg
    unfold D
    positivity
  let A := 2 * (1 + 18432 * B)
  have hA : 0<A := by unfold A; positivity
  refine ⟨D+8*A,u₀,by positivity,hu₀,?_⟩
  intro χ ζ hχ hζ f hf φ hφ ε d q a c e h L hε hd hd1 hq ha hc he hce hlen hu hh hL hlog z
  have h₀ := sub_nonneg.mpr hce
  have hh₀ := h₀.trans hlen
  by_cases hde : d ≤ e-c
  · have hb := iu_row_sq hχ hζ hf hφ hB.le (u₀:=u₀)
      (fun t s w y r ht hs hst hsu hy hr => hTM f hf φ hφ
        (fun t ht s hs => im_map hf hφ hs ht) t ht s hs hst hsu w y r hy hr)
      hε hd hd1 hq ha hc he (sub_pos.mp (hd.trans_le hde)) (hlen.trans hu) (hlen.trans hh) hde z
    refine hb.trans ?_
    calc
      _ ≤ A*q^2*h*(2*L)^3 := by
        change A*q^2*(e-c)*(1+|Real.log d|)^3 ≤ _
        gcongr; linarith
      _ = 8*A*q^2*h*L^3 := by ring
      _ ≤ _ := by gcongr; linarith
  · have hb := im_row_L2 hχ hζ hf hφ ha hc he hε hd hq z
    rw [abs_of_nonneg h₀,inv_div] at hb
    have hdiv : (e-c)^2/d ≤ h := by
      rw [div_le_iff₀ hd,sq]
      exact mul_le_mul hlen (lt_of_not_ge hde).le h₀ hh₀
    refine hb.trans ?_
    calc
      _ = D*q^2*((e-c)^2/d) := by unfold D; ring
      _ ≤ (D+8*A)*q^2*h := by gcongr; linarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL)

end ChaosF.Proofs
