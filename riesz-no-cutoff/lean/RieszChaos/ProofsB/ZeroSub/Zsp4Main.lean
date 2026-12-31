module

public import RieszChaos.ProofsB.ZeroSub.ZspDefs
public import RieszChaos.ProofsB.ZeroSub.Zsp4Unif
public import RieszChaos.ProofsB.ZeroSub.Zsp4HSUnif
public import RieszChaos.ProofsB.ZeroSub.Zsp4Cont
public import RieszChaos.ProofsB.ZeroSub.Zsp4Fam
public import RieszChaos.ProofsB.ZeroSub.Zsp4Mem
public import RieszChaos.ProofsB.ZeroSub.Zsp4Bridge
public import RieszChaos.ProofsB.ZeroSub.Zsp4Help
public import RieszChaos.ProofsB.VarSup.ProcessPLip

/-! # zsp_4 (L4): the Lipschitz bound of the backward kernel in the terminal time (ZspPLip) -/

@[expose] public section

open MeasureTheory Filter Set RieszChaos.Proofs
open scoped ENNReal Topology InnerProductSpace

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}

theorem zsp_4_plip (hα1 : 1 < α) (hα2 : α ≤ maxSubcriticalAlpha) (hf : FlatProfile α T f)
    (H : ZsbFamily α T f F (rieszField α f)) (D : LinearisedData α T f) (hχ : SmoothCutoff χ)
    (P : ZsbArray D F χ) (hP : ZsbRegular P) (hb : ZspBasic D F) :
    ZspPLip D P := by
  have hα : IsRieszExponent α :=
    ⟨hα1, lt_of_le_of_lt hα2 (by unfold maxSubcriticalAlpha; norm_num)⟩
  have h2 : α ≤ 2 := le_trans hα2 (by unfold maxSubcriticalAlpha; norm_num)
  have hT : 0 < T := H.hT
  have hT1 : (0 : ℝ) ≤ T + 1 := by linarith
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith⟩
  have hnn : ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ F N t z :=
    fun N hN t ht z => ((H.trans N hN).positive t ht z).le
  -- uniform constants of the family (B3)
  obtain ⟨A8, hA8, hdec8⟩ := H.decay 8
  obtain ⟨A16, hA16, hdec16⟩ := H.decay 16
  obtain ⟨K, hK0, hsc⟩ := H.score (1 / 16) (by norm_num) (by norm_num)
  obtain ⟨Cρ, CΨ, hCρ, hCΨ, hfam⟩ := zsp4_fam_unif T ⟨A16, hA16, hdec16⟩
    (fun N hN t ht z => hnn N hN t ht z) ⟨K, hK0, fun N hN t ht z => (hsc N hN t ht).1 z⟩
  -- uniform operator and Hilbert-Schmidt constants (B1)
  obtain ⟨Bop, hBop0, hop⟩ := zsp4_op_unif hα hχ hCρ hCΨ
  obtain ⟨Chs, hChs0, hhs⟩ := zsp4_hs_unif hα h2 hχ hCρ hCΨ
  set M : ℝ := ∑' n : ℕ, (Bop * (T + 1)) ^ n / n.factorial with hMdef
  have hM0 : 0 ≤ M := tsum_nonneg fun n =>
    div_nonneg (pow_nonneg (mul_nonneg hBop0 hT1) _) (Nat.cast_nonneg _)
  refine ⟨2 * M * Chs * M, mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hM0) hChs0) hM0, ?_⟩
  intro R hR hR1 N hN s hs t ht u hu
  -- slice facts for the family
  have hFmt : ∀ t ∈ profileTimeInterval T, Measurable (F N t) := fun t ht => H.meas N t ht
  have hΦm : ∀ t ∈ profileTimeInterval T, Measurable (D.Φ t 0) :=
    fun t ht => zsp4_flow_meas D.frame.characteristics.contDiffOn ht
  have hΦmp : ∀ t ∈ profileTimeInterval T,
      MeasurePreserving (D.Φ t 0) (vlasovMeasure (F N) 0) (vlasovMeasure (F N) t) :=
    fun t ht => hb.push N hN 0 h0 t ht
  have hψm : ∀ t ∈ profileTimeInterval T, Measurable (velocityScore (F N) t) :=
    fun t ht => H.score_meas N hN t ht
  have hEm : ∀ t ∈ profileTimeInterval T, ∀ R' : ℝ, 0 < R' →
      Measurable (fun x : Pos => regularisedRieszField α χ R' (F N) t x) :=
    fun t ht R' hR' => zsp4_field_meas hα (H.trans N hN) hA8
      (fun t' ht' z => hdec8 N hN t' ht' z) hχ hR' ht
  -- the operator bound and the Hilbert-Schmidt bound of the time-zero family
  have hopR : ∀ r ∈ profileTimeInterval T, ‖(P R hR N hN).TR r‖ ≤ Bop := fun r hr =>
    hop (F N) D.Φ r (fun z => hnn N hN r hr z) (hFmt r hr) (hΦm r hr) (hΦmp r hr) (hψm r hr)
      (fun R' hR' => hEm r hr R' hR') (fun x => (hfam N hN r hr).1 x)
      (fun x => (hfam N hN r hr).2 x) R hR ((P R hR N hN).TR r) ((P R hR N hN).prop.represents r hr)
  have hct : ContinuousOn (P R hR N hN).TR (profileTimeInterval T) :=
    zsp4_TR_continuousOn hα1 hα2 hf H D hχ P hP hb R hR N hN
  have hHS : ∀ r ∈ profileTimeInterval T,
      ∃ h : IsHilbertSchmidt ((P R hR N hN).TR r), hsNorm _ h ≤ Chs / R := by
    intro r hr
    refine zsp4_hs_of_bound ((P R hR N hN).prop.represents r hr)
      (zsp4_pulled_meas hχ hR (hFmt r hr) (hΦm r hr) (hψm r hr) (hEm r hr R hR)).aestronglyMeasurable
      (div_nonneg hChs0 hR.le) ?_
    exact hhs (F N) D.Φ r (fun z => hnn N hN r hr z) (hFmt r hr) (hΦm r hr) (hΦmp r hr)
      (hψm r hr) (fun R' hR' => hEm r hr R' hR') (fun x => (hfam N hN r hr).1 x)
      (fun x => (hfam N hN r hr).2 x) R hR hR1
  -- the uniform bound of the propagator
  have hVn : ∀ v ∈ profileTimeInterval T, ∀ w ∈ profileTimeInterval T,
      ‖(P R hR N hN).UR v w‖ ≤ M :=
    fun v hv w hw => varSup_prop_bound hT1 (P R hR N hN).prop hct Bop hBop0 hopR hv hw
  -- the Hilbert-Schmidt difference of the propagators (model: `varSup_process_u_lip`)
  obtain ⟨hdiffU, hdiffUb⟩ := varSup_process_u_lip hT1 (P R hR N hN).prop hct
    (div_nonneg hChs0 hR.le) hM0 hHS hVn hs hu ht
  obtain ⟨hgram, hgbd⟩ := varSup_gram_bound hM0 (hVn t ht s hs) (hVn u hu s hs)
    ⟨hdiffU, hdiffUb⟩
  -- the weight in L²
  have hF0' : ∀ N : ℕ, 1 ≤ N → ∀ z : Phase, 0 ≤ F N 0 z := fun N hN z => hnn N hN 0 h0 z
  have hFm0 : ∀ N : ℕ, 1 ≤ N → Measurable (F N 0) := fun N _ => H.meas N 0 h0
  obtain ⟨c8, hc8, hw8⟩ := hb.weight (1 / 8) (by norm_num) (by norm_num)
  have hfinW : ∫⁻ z, ENNReal.ofReal (F N 0 z ^ (-(1 / 8 : ℝ)))
      ∂(vlasovMeasure (F N) 0) < ⊤ :=
    lt_of_le_of_lt (hw8 N hN 0 h0).1 hc8
  have hVmem : MemLp (fun z => F N 0 z ^ (-(1 / 16 : ℝ))) 2 (vlasovMeasure (F N) 0) :=
    zsp4_memLp_pow (hFm0 N hN) (hF0' N hN) hfinW
  -- the kernel bound and measurability of the slices
  obtain ⟨CP, hCP, hPb'⟩ := hP.2.1 R hR (1 / 32) (by norm_num) (by norm_num)
  have hPbd : ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T, ∀ z w : Phase,
      |(P R hR N hN).P s t z w| ≤ CP * F N 0 z ^ (-(1 / 16 : ℝ)) * F N 0 w ^ (-(1 / 16 : ℝ)) := by
    intro s hs t ht z w
    have h := hPb' N hN s hs t ht
    dsimp only at h
    have h' := (h.2.2 z w).2.2
    have e : (-(2 * (1 / 32 : ℝ))) = -(1 / 16 : ℝ) := by norm_num
    rw [e] at h'
    refine le_trans ?_ h'
    exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
      (le_add_of_nonneg_right (norm_nonneg _)) (abs_nonneg _)) (norm_nonneg _)
  have hPmeas : ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      Measurable (fun w : Phase => (P R hR N hN).P s t z w) := by
    intro s hs t ht z
    exact ((hP.1 R hR N hN).comp_continuous (f := fun w : Phase => ((s, t), (z, w)))
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      (fun w => ⟨⟨hs, ht⟩, mem_univ _⟩)).measurable
  -- the representation of the difference (B5)
  have hint : ∀ f : Lp ℝ 2 (vlasovMeasure (F N) 0), ∀ᵐ x ∂(vlasovMeasure (F N) 0),
      Integrable (fun y => (P R hR N hN).P s t x y * (f : Phase → ℝ) y) (vlasovMeasure (F N) 0) ∧
        Integrable (fun y => (P R hR N hN).P s u x y * (f : Phase → ℝ) y)
          (vlasovMeasure (F N) 0) :=
    fun f => Eventually.of_forall fun x =>
      ⟨zsp4_kernel_int hVmem (fun z w => hPbd s hs t ht z w) (fun z => hPmeas s hs t ht z) f x,
        zsp4_kernel_int hVmem (fun z w => hPbd s hs u hu z w) (fun z => hPmeas s hs u hu z) f x⟩
  have hrep := zsp4_rep_sub ((P R hR N hN).represents s hs t ht)
    ((P R hR N hN).represents s hs u hu) hint
  -- the kernel difference is in L², and its HS norm squared is its L² norm squared
  have hmemH := zsp4_memLp_H P hP hb h0 hF0' hFm0 hR N hN hs ht hu
  have hsq := krn_hsNorm_sq_eq hmemH hrep hgram
  refine ⟨hmemH, ?_⟩
  rw [← hsq]
  have hle : hsNorm _ hgram ≤ 2 * M * Chs * M / R * dist t u := by
    calc hsNorm _ hgram ≤ 2 * M * (dist u t * (Chs / R * M)) := hgbd
      _ = 2 * M * Chs * M / R * dist t u := by rw [dist_comm u t]; ring
  exact pow_le_pow_left₀ (by unfold hsNorm; positivity) hle 2

end RieszChaos.ProofsB
