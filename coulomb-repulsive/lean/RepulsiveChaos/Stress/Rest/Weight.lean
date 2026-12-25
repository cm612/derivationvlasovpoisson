module
public import RepulsiveChaos.Stress.Rest.Radius

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

/-- Useful continuous extension of parameters on the closed time interval. -/
noncomputable def restClamp (T : ℝ) (t : ℝ) : ℝ := max 0 (min T t)

theorem restClamp_cont (T : ℝ) : Continuous (restClamp T) :=
  continuous_const.max (continuous_const.min continuous_id)

theorem restClamp_mem {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : restClamp T t ∈ Icc 0 T :=
  ⟨le_max_left _ _,max_le hT (min_le_left _ _)⟩

theorem restClamp_eq {T t : ℝ} (ht : t ∈ Icc 0 T) : restClamp T t = t := by
  unfold restClamp
  rw [min_eq_right ht.2,max_eq_right ht.1]

/-- Jointly continuous version of the excursion vector, clamping only the
time (not the chord parameter). -/
theorem excursionVector_clamp_cont {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T)
    (P : CoordinateProj d) (b : Frame) (φ : Space (d+1) → ℝ) (hφ : AdmissibleTest φ)
    (i j : Fin n) (hij : i ≠ j) :
    Continuous (fun q : ℝ × ℝ => excursionVector a P H (restClamp (H*s) q.1) b φ i j q.2) := by
  obtain ⟨k, -, hH1, -⟩ := hH
  have hH0 : 0 ≤ H := zero_le_one.trans hH1
  have ht : 0 ≤ H*s := mul_nonneg hH0 hs.1
  have hk : Continuous (fun q : ℝ × ℝ => restClamp (H*s) q.1) := (restClamp_cont _).comp continuous_fst
  have hkm : ∀ q : ℝ × ℝ, restClamp (H*s) q.1 ∈ Icc 0 (H*s) := fun q => restClamp_mem ht q.1
  have hN := (scaledN_cont ha hH1 hs hij).comp_continuous hk hkm
  have hP := (frameP_cont ha P hH1 hs hij).comp_continuous hk hkm
  obtain ⟨_, hZi, _, _⟩ := scaled_pieces ha P hH1 hs b i j
  obtain ⟨_, hZj, _, _⟩ := scaled_pieces ha P hH1 hs b j i
  have hi := hZi.comp_continuous hk hkm
  have hj := hZj.comp_continuous hk hkm
  have hch : Continuous (fun q : ℝ × ℝ => chord q.2 (frameZ a P H (restClamp (H*s) q.1) b i)
        (frameZ a P H (restClamp (H*s) q.1) b j)) := by
    unfold chord
    exact ((continuous_const.sub continuous_snd).smul hj).add (continuous_snd.smul hi)
  have hgrad : Continuous (gradient φ) := (gradient_differentiable_of_contDiff hφ.2.1).continuous
  have hinner : Continuous (fun q : ℝ × ℝ => inner ℝ
      (frameP a P H (restClamp (H*s) q.1) i j)
      (gradient φ (chord q.2 (frameZ a P H (restClamp (H*s) q.1) b i)
        (frameZ a P H (restClamp (H*s) q.1) b j)))) :=
    hP.inner (hgrad.comp hch)
  unfold excursionVector
  exact hinner.smul hN

/-- A continuous frame weight and a continuous two-variable vector yield
a measurable affine excursion summand. -/
theorem rest_affine_weight_meas (C : ℝ → ℝ) (V : ℝ × ℝ → Pos)
    (hC : Continuous C) (hV : Continuous V) :
    Measurable (fun e : ℝ × ℝ => min (C e.1) (C e.2) *
      (∫ u in Icc (0:ℝ) 1, ‖V (e.2,u)-V (e.1,u)‖)) := by
  let q1 : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun q => (q.1.1,q.2)
  let q2 : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun q => (q.1.2,q.2)
  have hq1 : Continuous q1 := (continuous_fst.comp continuous_fst).prodMk continuous_snd
  have hq2 : Continuous q2 := (continuous_snd.comp continuous_fst).prodMk continuous_snd
  have hV1 : Continuous (V ∘ q1) := hV.comp hq1
  have hV2 : Continuous (V ∘ q2) := hV.comp hq2
  have hInt : Measurable (fun e : ℝ × ℝ => ∫ u in Icc (0:ℝ) 1, ‖V (e.2,u)-V (e.1,u)‖) :=
    ((hV2.sub hV1).norm.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Icc (0:ℝ) 1))).measurable
  have hC1 : Continuous (fun e : ℝ × ℝ => C e.1) := hC.comp continuous_fst
  have hC2 : Continuous (fun e : ℝ × ℝ => C e.2) := hC.comp continuous_snd
  exact (hC1.min hC2).measurable.mul hInt

set_option maxHeartbeats 600000 in
/-- A4. Weight measurability on the closed time square; the extension
is identically zero off that square. -/
theorem excursion_weight_measurable {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (P : CoordinateProj d) (c : FrameTests d)
    (hc : c.Valid) (i j : Fin n) (hij : i ≠ j) :
    Measurable (fun e : ℝ × ℝ => if e ∈ Icc 0 (H * s) ×ˢ Icc 0 (H * s) then
      ENNReal.ofReal (excursionDirection a H i j e + excursionAffine a P H c i j e) else 0) := by
  classical
  obtain ⟨k, hk, hH1, hH2⟩ := hH
  have hH : speedScale p H := ⟨k,hk,hH1,hH2⟩
  have ht : 0 ≤ H*s := mul_nonneg (zero_le_one.trans hH1) hs.1
  let K := restClamp (H*s)
  let E : ℝ × ℝ → ℝ × ℝ := fun e => (K e.1,K e.2)
  have hK : Continuous K := restClamp_cont _
  have hKm : ∀ t, K t ∈ Icc 0 (H*s) := restClamp_mem ht
  have hN : Continuous (fun t => scaledN a H (K t) i j) :=
    (scaledN_cont ha hH1 hs hij).comp_continuous hK hKm
  have hDir : Continuous (fun e : ℝ × ℝ => excursionDirection a H i j (E e)) := by
    unfold excursionDirection E crossNorm
    have h1 : Continuous (fun e : ℝ × ℝ => scaledN a H (K e.1) i j) := hN.comp continuous_fst
    have h2 : Continuous (fun e : ℝ × ℝ => scaledN a H (K e.2) i j) := hN.comp continuous_snd
    have hInner : Continuous (fun e : ℝ × ℝ => inner ℝ (scaledN a H (K e.1) i j) (scaledN a H (K e.2) i j)) :=
      h1.inner h2
    exact ((((h1.norm.pow 2).mul (h2.norm.pow 2)).sub (hInner.pow 2))).sqrt
  have hAff : Measurable (fun e : ℝ × ℝ => excursionAffine a P H c i j (E e)) := by
    unfold excursionAffine E
    apply Finset.measurable_sum
    intro b hb
    obtain ⟨_, _, _, hChi⟩ := scaled_pieces ha P hH1 hs b i j
    have hC : Continuous (fun t => frameChi a H (K t) b i) :=
      hChi.comp_continuous hK hKm
    let V : ℝ × ℝ → Pos := fun q => excursionVector a P H (K q.1) b (c.test b) i j q.2
    have hV : Continuous V := excursionVector_clamp_cont p a ha hH hs P b (c.test b) (hc b hb) i j hij
    exact rest_affine_weight_meas (fun t => frameChi a H (K t) b i) V hC hV
  have hM : Measurable (fun e : ℝ × ℝ => ENNReal.ofReal
      (excursionDirection a H i j (E e) + excursionAffine a P H c i j (E e))) :=
    ENNReal.measurable_ofReal.comp (hDir.measurable.add hAff)
  have hS : MeasurableSet (Icc 0 (H*s) ×ˢ Icc 0 (H*s)) := measurableSet_Icc.prod measurableSet_Icc
  have hEq (e : ℝ × ℝ) (he : e ∈ Icc 0 (H*s) ×ˢ Icc 0 (H*s)) : E e = e := by
    exact Prod.ext (restClamp_eq he.1) (restClamp_eq he.2)
  have hM' : Measurable (fun e : ℝ × ℝ => if e ∈ Icc 0 (H*s) ×ˢ Icc 0 (H*s) then
      ENNReal.ofReal (excursionDirection a H i j (E e) + excursionAffine a P H c i j (E e)) else 0) :=
    Measurable.ite hS hM measurable_const
  convert hM' using 1
  funext e
  by_cases he : e ∈ Icc 0 (H*s) ×ˢ Icc 0 (H*s)
  · simp only [if_pos he,hEq e he]
  · simp only [if_neg he]

end RepulsiveChaos.StressRest
