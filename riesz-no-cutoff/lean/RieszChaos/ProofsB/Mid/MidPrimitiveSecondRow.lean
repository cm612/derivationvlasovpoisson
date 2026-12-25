module

public import RieszChaos.ProofsB.Mid.MidPFirst
public import RieszChaos.ProofsB.Mid.MidSecondRowReal
public import RieszChaos.ProofsB.Mid.MidPrimitiveRegBound

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

/-- Actual primitive row in real Bochner integrals, as needed by the
proper i-projection. Reuses M1; no gradient hypothesis and no
additional N power. -/
theorem mid_primitive_second_row {α T d : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα1 : 1<α) (hα2 : α≤2) (hd0 : 0≤d) (hdα : d≤2-α) (hd : d<1/2)
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ h₀ : ℝ,0 < h₀ ∧ ∃ C : ℝ,0 ≤ C ∧ ∀ r h : ℝ,0 < r → r ≤ h → h ≤ h₀ →
      ∀ s∈Icc 0 T,∀ i : Phase,
      let p := shlP T h α χ r f Φ s
      Integrable (fun j=>p i j^2) (vlasovMeasure f s) ∧
      (∫ j,p i j^2 ∂(vlasovMeasure f s)) ≤ (C*Real.sqrt h*r^d)^2 := by
  obtain ⟨h₀,hh₀,C,hC,H⟩ := indf_M1L2 hα1 hα2 hd0 hdα hd hχ hbase hframe
  refine ⟨min h₀ 1,lt_min hh₀ zero_lt_one,C,hC,?_⟩
  intro r h hr hrh hh0 s hs i
  have hh : 0<h := hr.trans_le hrh
  have hR : IsRieszExponent α := ⟨hα1,by linarith⟩
  obtain ⟨K,hK,HK⟩ := mid_primitive_reg_bound hR hbase hframe hχ hr
  obtain ⟨_,hm,_,_⟩ := HK s hs h hh (hh0.trans (min_le_right _ _))
  have hK := (H r h s hr hrh (hh0.trans (min_le_left _ _)) hs).1 i
  change (∫⁻ j,ENNReal.ofReal (shlP T h α χ r f Φ s i j^2) ∂(vlasovMeasure f s))≤ENNReal.ofReal (C^2*h*r^(2*d)) at hK
  dsimp only
  generalize he : shlP T h α χ r f Φ s = p at *
  have hp : Measurable (p i) := hm.comp (measurable_const.prodMk measurable_id)
  have hB : 0≤C^2*h*r^(2*d) := by positivity
  obtain ⟨hI,hR⟩ := mid_second_row_real (p i) hp hB hK
  refine ⟨hI,hR.trans_eq ?_⟩
  have he' : (r^d)^2=r^(2*d) := by rw [←Real.rpow_natCast,←Real.rpow_mul hr.le]; congr 1; ring
  rw [mul_pow,mul_pow,Real.sq_sqrt hh.le,he']

end RieszChaos.ProofsB
