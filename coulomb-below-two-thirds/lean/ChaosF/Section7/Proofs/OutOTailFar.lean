module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.OutOTailFarScale
public import ChaosF.Section7.Proofs.OutOTailSecond
public import ChaosF.Section7.Proofs.OutOTailMeas
public import ChaosF.Section7.Proofs.ArrWeightedMainTail
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! # Concentration of the far-cutoff exterior impulse -/

@[expose] public section
namespace ChaosF.Proofs

open MeasureTheory Set S7

private theorem out_o_tail_far_mean {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Ω → ℝ)
    (hF : Measurable F) {M : ℝ} (_hM : 0 ≤ M) (hb : ∀ Z, 0 ≤ F Z ∧ F Z ≤ M) :
    (∫ Z, F Z ∂μ) ≤ Real.sqrt (∫ Z, F Z ^ 2 ∂μ) := by
  have hi : Integrable F μ := Integrable.of_bound hF.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun Z => by rw [Real.norm_of_nonneg (hb Z).1]; exact (hb Z).2)
  have hi₂ : Integrable (fun Z => F Z ^ 2) μ :=
    Integrable.of_bound (hF.pow_const 2).aestronglyMeasurable (M^2)
      (Filter.Eventually.of_forall fun Z => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hb Z).1 (hb Z).2 2)
  have hsq (Z : Ω) : Real.sqrt (F Z ^ 2) = F Z := Real.sqrt_sq (hb Z).1
  have hroot : Integrable (fun Z => Real.sqrt (F Z ^ 2)) μ := by simpa only [hsq] using hi
  simpa only [hsq] using Real.strictConcaveOn_sqrt.concaveOn.le_map_integral
    Real.continuous_sqrt.continuousOn isClosed_Ici
      (Filter.Eventually.of_forall fun Z => sq_nonneg (F Z)) hi₂ hroot

theorem out_o_tail_far (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ n : ℕ, ∀ {N : ℕ}, n ≤ N → ∀ (E : Env) (L : S7.Restart N),
      E.Good pad Cf cf → E.T = T → L.I.InTime E.T → L.Outer →
      ∀ (b : Bool) (J : Finset (Fin N)) (x : Phase) (w : ℝ → ℝ), Continuous w →
        (∀ u ∈ Icc L.I.a L.I.b, |w u| ≤ 1) →
        productLaw E.f (L.I.from' b) N
          {Z | T0 L/8 < ‖out_o_tail_Z E L.I b χ (out_o_far N) w J Z x‖} ≤
            ENNReal.ofReal (2*Real.exp (-(a*likelihoodScale N))) := by
  obtain ⟨C,hC,hsecond⟩ := out_o_tail_second χ hχ T pad Cf cf
  obtain ⟨n,hn⟩ := out_o_far_scale C a hC ha
  refine ⟨max 2 n, ?_⟩
  intro N hN E L he hT ht hO b J x w hw hw₁
  have hn₂ : 2 ≤ N := by omega
  have hn₀ : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hn₁ : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hh : 0 < L.I.h := by rw [hO.1]; exact Real.rpow_pos_of_pos hn₀ _
  have hh₁ : L.I.h ≤ 1 := by
    rw [hO.1]
    exact Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [sch1,powScale,eta])
  let d := out_o_far N
  let t := a*likelihoodScale N
  let B := 32*charge N*L.I.h/d^2
  let M := 32*L.I.h/d^2
  have hq : 0 < charge N := inv_pos.mpr hn₀
  obtain ⟨ht₁,hqr,hrd,hd₁,hlevel⟩ := hn (N := N) (by omega) L hO
  have hqd : charge N ≤ d := hqr.trans hrd
  have hd : 0 < d := hq.trans_le hqd
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let μ := RepulsiveChaos.markLaw E.f (L.I.from' b)
  let ν := productLaw E.f (L.I.from' b) N
  have : IsProbabilityMeasure μ :=
    (dns_markLaw_facts he.data.toDensData _ (miss_padded he ht (miss_from_mem ht b))).1
  have : IsProbabilityMeasure ν :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin N => μ))
  let F (Z : Config N) := ‖out_o_tail_Z E L.I b χ d w J Z x‖
  obtain ⟨hjoint,hpoint,hchange⟩ := out_o_tail_meas χ hχ T pad Cf cf hn₂ E L.I he hT
    ht hh hh₁ d hqd hd₁ b J w hw hw₁
  have hmap : Measurable (fun Z : Config N => (Z,x)) := measurable_id.prodMk measurable_const
  have hF : Measurable F := by
    have hcomp := hjoint.comp hmap
    exact hcomp.norm
  have hFb : ∀ Z, 0 ≤ F Z ∧ F Z ≤ M := fun Z => ⟨norm_nonneg _, hpoint Z x⟩
  have hsecond' : (∫ Z, F Z^2 ∂ν) ≤ C*logScale N^3*charge N*L.I.h := by
    exact hsecond hn₂ E L.I he hT ht hh hh₁ d hqd hd₁ b J x w hw hw₁
  have hmean := (out_o_tail_far_mean ν F hF hM hFb).trans (Real.sqrt_le_sqrt hsecond')
  have hrep (Z Z' : Config N) (k : Fin N) (heq : ∀ i, i ≠ k → Z i = Z' i) :
      F Z - F Z' ≤ B+B :=
    ((norm_sub_norm_le _ _).trans (hchange Z Z' k heq x)).trans (le_add_of_nonneg_right hB)
  have htail := arr_weighted_main_tail μ (fun _ => B) hB (sq_nonneg B) ht₁
    (fun _ => ⟨hB,le_rfl⟩) (integrable_const (B^2)) (by simp) N F hF
    ⟨M, fun Z => by rw [abs_of_nonneg (hFb Z).1]; exact (hFb Z).2⟩ hrep
  have H : (∫ Z, F Z ∂ν) + 16*(Real.sqrt (t*((N:ℝ)*B^2))+t*B) ≤ T0 L/8 :=
    (add_le_add hmean le_rfl).trans hlevel
  exact (measure_mono (fun Z hZ => H.trans_lt hZ)).trans htail

end ChaosF.Proofs
