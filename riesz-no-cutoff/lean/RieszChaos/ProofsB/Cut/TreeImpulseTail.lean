module

public import RieszChaos.ProofsB.Cut.TreeImpulseEnvelope
public import RieszChaos.ProofsB.Cut.TreeMarkPower
public import RieszChaos.ProofsB.Cut.TriOrdinaryTail
public import RieszChaos.ProofsB.Cut.RepPolyTail

@[expose] public section
namespace RieszChaos.ProofsB
open Filter Set MeasureTheory
open scoped ENNReal

/-- Every prescribed even impulse moment on the ordinary exceptional set
is superpolynomially small. -/
theorem cut_tree_impulse_tail (D : CutTrial) (hD : cut_forest_ordinary D)
    {δ : ℝ} (hδ : 0 < δ) (r : ℕ) (p : ℝ) :
    ∃ B ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
    ∀ i j : Fin N, i ≠ j →
    let P := cut_triple_abs_visit D n N s i j
    let μ := productLaw (D.F N) s N
    let E := (cut_tri_good_marks D s N δ)ᶜ
    Integrable (fun Z => P Z^(2*r)) μ ∧
    (∫ Z in E, P Z^(2*r) ∂μ) ≤ B*(N:ℝ)^(-p) := by
  obtain ⟨hf,hF⟩ := cut_forest_base hD
  obtain ⟨k,C,e,hC,HC⟩ := cut_tree_impulse_envelope D hD
  obtain ⟨A,hA,HA⟩ := cut_tree_mark_power hf D.flow D.frame k (4*r)
  let L := A*C^(4*r)
  let q := e*((4*r:ℕ):ℝ)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨L^(1/2:ℝ),Real.rpow_nonneg hL _,?_⟩
  filter_upwards [cut_tri_ordinary_tail_probability D hf hF hδ (q+2*p),
    eventually_ge_atTop (1:ℕ)] with N Hprob hN
  intro s hs n hn i j hij P μ E
  obtain ⟨hm,hb⟩ := HC N hN s hs n hn i j hij
  obtain ⟨hi,hI⟩ := HA N s (profileTimeInterval_subset hs) i j P hm
    (C*(N:ℝ)^e) (by positivity) hb
  rw [← hF N] at hi hI
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  let : IsProbabilityMeasure (oneParticleMeasure (D.F N s)) :=
    D.prob N hN s (profileTimeInterval_subset hs)
  let : IsFiniteMeasure μ := by unfold μ productLaw productMeasure; infer_instance
  have hP (Z : Config N) : 0 ≤ P Z := intervalIntegral.integral_nonneg
    (signH_pos D.row hN).le (fun _ _ => abs_nonneg _)
  simp_rw [abs_of_nonneg (hP _)] at hi hI
  let F := fun Z : Config N => P Z^r
  have h₂ (Z : Config N) : F Z^2 = P Z^(2*r) := by dsimp only [F]; rw [← pow_mul,Nat.mul_comm]
  have h₄ (Z : Config N) : F Z^4 = P Z^(4*r) := by dsimp only [F]; rw [← pow_mul,Nat.mul_comm]
  have hlp : MemLp (fun Z => F Z^2) (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal (2:ℝ) = 2 by norm_num]
    apply (memLp_two_iff_integrable_sq ((hm.pow_const r).pow_const 2).aestronglyMeasurable).2
    simpa only [F,← pow_mul,show r*2*2 = 4*r by omega] using hi
  have hI' : (∫ Z, F Z^4 ∂μ) ≤ L * (N:ℝ)^q := by
    simp_rw [h₄]
    refine hI.trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast ((N:ℝ)^e) (4*r), ← Real.rpow_mul hN'.le]
    dsimp [L,q]
    ring
  have hprob : μ.real E ≤ (N:ℝ)^(-(q+2*p)) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (Hprob s hs)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hE : MeasurableSet E := (cut_tri_good_marks_measurable D hf s hs N δ).compl
  rw [← show (fun Z => F Z^2) = fun Z => P Z^(2*r) from funext h₂]
  exact ⟨hlp.integrable (by norm_num),cut_repeat_poly_tail hE hlp hN' hL hI' hprob⟩

end RieszChaos.ProofsB
