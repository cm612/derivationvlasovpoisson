module

public import ChaosF.Section6.Proofs.CoarseTupleKernels
public import ChaosF.Section6.Proofs.CoarseLaw
public import ChaosF.Section7.Proofs.MkrMat1

/-! # Marker matchings, kernels and their means (J4-I, part 1)

Window kernels on phase space: `mkrKern F N s J r z z'` is `1` when both speeds are at most
`L²` and the Vlasov paths launched at `s` come within `r` at some time of `J`, else `0`.
The kernel for the pair `(i,j)` (visit in `[t₁,t₂]`) uses `J = Icc α θ`, `r = (A+1)R`; the
witness kernel uses `J = Icc α θ ∩ {|t-s| ≤ 4h'}`, `r = 7R`; the kernel of the third label is the
coarse kernel `coarseBcap` (`min 1` of `coarseB`, which is `Bw` on `Icc α θ`). -/

@[expose] public section
namespace ChaosF.S7

open Set MeasureTheory S6 ChaosF.Proofs
open scoped ENNReal

variable {N : ℕ}

open Classical in
/-- The window kernel: both speeds at most `L²`, and a visit within `r` at a time of `J`. -/
noncomputable def mkrKern (F : Pred) (N : ℕ) (s : ℝ) (J : Set ℝ) (r : ℝ) (z z' : Phase) : ℝ :=
  if ‖z.2‖ ≤ logScale N ^ 2 ∧ ‖z'.2‖ ≤ logScale N ^ 2 ∧
      ∃ t ∈ J, ‖(F.E.φ t s z).1 - (F.E.φ t s z').1‖ ≤ r then 1 else 0

open Classical in
theorem mkrKern_symm (F : Pred) (N : ℕ) (s : ℝ) (J : Set ℝ) (r : ℝ) (z z' : Phase) :
    mkrKern F N s J r z z' = mkrKern F N s J r z' z := by
  unfold mkrKern
  have key : (‖z.2‖ ≤ logScale N ^ 2 ∧ ‖z'.2‖ ≤ logScale N ^ 2 ∧
      ∃ t ∈ J, ‖(F.E.φ t s z).1 - (F.E.φ t s z').1‖ ≤ r) ↔
      (‖z'.2‖ ≤ logScale N ^ 2 ∧ ‖z.2‖ ≤ logScale N ^ 2 ∧
      ∃ t ∈ J, ‖(F.E.φ t s z').1 - (F.E.φ t s z).1‖ ≤ r) := by
    simp only [norm_sub_rev (F.E.φ _ s z).1]
    tauto
  exact if_congr key rfl rfl

open Classical in
theorem mkrKern_mem (F : Pred) (N : ℕ) (s : ℝ) (J : Set ℝ) (r : ℝ) (z z' : Phase) :
    0 ≤ mkrKern F N s J r z z' ∧ mkrKern F N s J r z z' ≤ 1 := by
  unfold mkrKern
  split_ifs <;> norm_num

/-- The flow is jointly continuous on the window: the visit set of a compact interval is closed. -/
theorem mkr_closed_visit {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {s : ℝ} (hs : s ∈ paddedWindow T pad) (a e r : ℝ)
    (hI : Icc a e ⊆ paddedWindow T pad) :
    MeasurableSet {p : Phase × Phase | ∃ t ∈ Icc a e, ‖(φ t s p.1).1 - (φ t s p.2).1‖ ≤ r} := by
  haveI : CompactSpace (Icc a e) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hg : ContinuousOn (fun u : ℝ × ℝ × Phase => φ u.1 u.2.1 u.2.2)
      (paddedWindow T pad ×ˢ (paddedWindow T pad ×ˢ univ)) := hφ.joint_continuous
  have hc1 : Continuous (fun q : (Phase × Phase) × Icc a e => ((q.2 : ℝ), s, q.1.1)) :=
    (continuous_subtype_val.comp continuous_snd).prodMk
      (continuous_const.prodMk (continuous_fst.comp continuous_fst))
  have hc2 : Continuous (fun q : (Phase × Phase) × Icc a e => ((q.2 : ℝ), s, q.1.2)) :=
    (continuous_subtype_val.comp continuous_snd).prodMk
      (continuous_const.prodMk (continuous_snd.comp continuous_fst))
  have e1 : Continuous (fun q : (Phase × Phase) × Icc a e => φ (q.2 : ℝ) s q.1.1) :=
    hg.comp_continuous hc1 (fun q => ⟨hI q.2.2, hs, mem_univ _⟩)
  have e2 : Continuous (fun q : (Phase × Phase) × Icc a e => φ (q.2 : ℝ) s q.1.2) :=
    hg.comp_continuous hc2 (fun q => ⟨hI q.2.2, hs, mem_univ _⟩)
  have hH : Continuous (fun q : (Phase × Phase) × Icc a e =>
      ‖(φ (q.2 : ℝ) s q.1.1).1 - (φ (q.2 : ℝ) s q.1.2).1‖) :=
    ((continuous_fst.comp e1).sub (continuous_fst.comp e2)).norm
  have hCl : IsClosed {q : (Phase × Phase) × Icc a e |
      ‖(φ (q.2 : ℝ) s q.1.1).1 - (φ (q.2 : ℝ) s q.1.2).1‖ ≤ r} :=
    isClosed_le hH continuous_const
  have hE : {p : Phase × Phase | ∃ t ∈ Icc a e, ‖(φ t s p.1).1 - (φ t s p.2).1‖ ≤ r} =
      Prod.fst '' {q : (Phase × Phase) × Icc a e |
        ‖(φ (q.2 : ℝ) s q.1.1).1 - (φ (q.2 : ℝ) s q.1.2).1‖ ≤ r} := by
    ext p
    constructor
    · rintro ⟨t, ht, h⟩
      exact ⟨(p, ⟨t, ht⟩), h, rfl⟩
    · rintro ⟨⟨p', t⟩, h, rfl⟩
      exact ⟨t.1, t.2, h⟩
  rw [hE]
  exact (isClosedMap_fst_of_compactSpace _ hCl).measurableSet

/-- The time integral of the third-label kernel is measurable in the pair of points. -/
theorem mkr_int_meas {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {s : ℝ} (hs : s ∈ paddedWindow T pad) (a e : ℝ) (hae : a ≤ e)
    (hI : Icc a e ⊆ paddedWindow T pad) (R : ℝ) :
    Measurable (fun p : Phase × Phase =>
      ∫ t in Icc a e, ((R + ‖(φ t s p.1).1 - (φ t s p.2).1‖) ^ 3)⁻¹) := by
  let k : ℝ → ℝ := fun t => max a (min e t)
  have hk : Continuous k := by unfold k; fun_prop
  have hkI : ∀ t, k t ∈ Icc a e := fun t => ⟨le_max_left _ _, max_le hae (min_le_left _ _)⟩
  have hki : ∀ t ∈ Icc a e, k t = t := fun t ht => by
    unfold k; rw [min_eq_right ht.2, max_eq_right ht.1]
  have hg : ContinuousOn (fun u : ℝ × ℝ × Phase => φ u.1 u.2.1 u.2.2)
      (paddedWindow T pad ×ˢ (paddedWindow T pad ×ˢ univ)) := hφ.joint_continuous
  have hc1 : Continuous (fun q : (Phase × Phase) × ℝ => (k q.2, s, q.1.1)) :=
    (hk.comp continuous_snd).prodMk (continuous_const.prodMk (continuous_fst.comp continuous_fst))
  have hc2 : Continuous (fun q : (Phase × Phase) × ℝ => (k q.2, s, q.1.2)) :=
    (hk.comp continuous_snd).prodMk (continuous_const.prodMk (continuous_snd.comp continuous_fst))
  have e1 : Continuous (fun q : (Phase × Phase) × ℝ => φ (k q.2) s q.1.1) :=
    hg.comp_continuous hc1 (fun q => ⟨hI (hkI q.2), hs, mem_univ _⟩)
  have e2 : Continuous (fun q : (Phase × Phase) × ℝ => φ (k q.2) s q.1.2) :=
    hg.comp_continuous hc2 (fun q => ⟨hI (hkI q.2), hs, mem_univ _⟩)
  have hΦ : Continuous (fun q : (Phase × Phase) × ℝ =>
      ‖(φ (k q.2) s q.1.1).1 - (φ (k q.2) s q.1.2).1‖) :=
    ((continuous_fst.comp e1).sub (continuous_fst.comp e2)).norm
  let G : (Phase × Phase) × ℝ → ℝ := fun q =>
    ((R + ‖(φ (k q.2) s q.1.1).1 - (φ (k q.2) s q.1.2).1‖) ^ 3)⁻¹
  have hG : Measurable G := ((measurable_const.add hΦ.measurable).pow_const 3).inv
  have hsm : StronglyMeasurable (Function.uncurry (fun (p : Phase × Phase) (t : ℝ) => G (p, t))) :=
    hG.stronglyMeasurable
  have hint := (hsm.integral_prod_right (ν := volume.restrict (Icc a e))).measurable
  have eqf : (fun p : Phase × Phase => ∫ t in Icc a e, ((R + ‖(φ t s p.1).1 - (φ t s p.2).1‖) ^ 3)⁻¹) =
      fun p => ∫ t, G (p, t) ∂(volume.restrict (Icc a e)) := by
    funext p
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    simp only [G, hki t ht]
  rw [eqf]
  exact hint

/-- **Measurability** of the window kernels on interval windows `Icc c d ⊆ [α, θ]`, and of the
third-label kernel (J4-IV, B). -/
theorem mkr_meas_proof (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N →
      ∀ (c d r : ℝ), c ≤ d → Icc c d ⊆ Icc F.α F.θ →
        Measurable (Function.uncurry (mkrKern F N s (Icc c d) r)) ∧
        Measurable (Function.uncurry (coarseBcap F N s)) := by
  refine ⟨0, fun F N s _ hF c d r _ hsub => ?_⟩
  have hp : 0 < pad := hF.env.data.pad_pos
  have hW : Icc F.α F.θ ⊆ paddedWindow F.E.T pad := fun t ht =>
    ⟨by linarith [hF.ok.start, ht.1], by linarith [hF.ok.stop, ht.2]⟩
  have hsP : s ∈ paddedWindow F.E.T pad := hW hF.mem
  have hWd : Icc c d ⊆ paddedWindow F.E.T pad := hsub.trans hW
  constructor
  · have hS : MeasurableSet {p : Phase × Phase | ‖p.1.2‖ ≤ logScale N ^ 2 ∧
        ‖p.2.2‖ ≤ logScale N ^ 2 ∧ ∃ t ∈ Icc c d, ‖(F.E.φ t s p.1).1 - (F.E.φ t s p.2).1‖ ≤ r} :=
      (measurableSet_le measurable_fst.snd.norm measurable_const).inter
        ((measurableSet_le measurable_snd.snd.norm measurable_const).inter
          (mkr_closed_visit hF.env.flow hsP c d r hWd))
    exact Measurable.ite hS measurable_const measurable_const
  · have hint := mkr_int_meas hF.env.flow hsP F.α F.θ hF.ok.order hW (scRf N)
    exact measurable_const.min (measurable_const.mul hint)

/-- The third-label kernel `coarseBcap` has mean `≲ q τ² L` under the coarse marginal. -/
theorem mkr_bcap_mean_proof (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N →
      F.Setup s P Bs T pad Cf cf N → ∀ μ : Measure Phase, μ = F.hatLaw N s → ∀ z : Phase,
        ∫⁻ z', ENNReal.ofReal (coarseBcap F N s z z') ∂μ ≤
          ENNReal.ofReal (C * charge N * scTau N ^ 2 * logScale N) := by
  obtain ⟨Cl, hCl, Nl, hl⟩ := coarse_laws P hP Bs T pad Cf cf
  by_cases hp : 0 < pad
  swap
  · refine ⟨1, one_pos, 0, ?_⟩
    intro F N s _ hF
    exact absurd hF.env.data.pad_pos hp
  obtain ⟨Ns, hNs⟩ := coarse_large_scales pad Cf hp
  refine ⟨32 * (1 + Cl) * |coarseMassK Cf cf| + 1, by positivity, max Nl Ns, ?_⟩
  intro F N s hN hF μ hμ z
  subst hμ
  obtain ⟨hpad, hsmall, hscale⟩ := hNs N (le_trans (le_max_right _ _) hN) hF.two
  obtain ⟨hprob, _, _, hup⟩ := hl F N s (le_trans (le_max_left _ _) hN) hF _ (Or.inl rfl)
  have := hprob
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hL1, _⟩ := coarse_scale_bounds N hF.two
  have hc : 0 ≤ charge N := by unfold charge; positivity
  have hL0 : 0 ≤ logScale N := by linarith
  have hτ2 : 0 ≤ scTau N ^ 2 := sq_nonneg _
  refine (coarseBcap_mean s P Bs T pad Cf cf hF hpad hsmall hscale _ (1 + Cl) (by linarith) hup z).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hA : 0 ≤ 32 * (1 + Cl) := by linarith
  have h1 : 32 * (1 + Cl) * coarseMassK Cf cf + 1 ≤ 32 * (1 + Cl) * |coarseMassK Cf cf| + 1 := by
    linarith [mul_le_mul_of_nonneg_left (le_abs_self (coarseMassK Cf cf)) hA]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h1 hc) hτ2) hL0

theorem mkr_bcap_symm (F : Pred) (N : ℕ) (s : ℝ) (z z' : Phase) :
    coarseBcap F N s z z' = coarseBcap F N s z' z := by
  unfold coarseBcap coarseB
  simp only [norm_sub_rev (F.E.φ _ s z).1 (F.E.φ _ s z').1]

theorem mkr_bcap_mem (F : Pred) (N : ℕ) (s : ℝ) (z z' : Phase) :
    0 ≤ coarseBcap F N s z z' ∧ coarseBcap F N s z z' ≤ 1 := by
  unfold coarseBcap
  exact ⟨le_min zero_le_one (by
      unfold coarseB
      apply mul_nonneg
      · unfold charge scTau powScale; positivity
      · apply integral_nonneg; intro t; unfold scRf powScale; positivity),
    min_le_left _ _⟩

/-- The coarse kernel is `min 1` of `Bw` on the whole interval: this is the rewriting used for the
marks `b_{il} = min 1 (Bw i l)`. -/
theorem mkr_bw_eq_coarseB (F : Pred) (N : ℕ) (s : ℝ) (Zh : Config N) (i l : Fin N) :
    min 1 (F.Bw s Zh (Icc F.α F.θ) i l) = coarseBcap F N s (Zh i) (Zh l) := by
  unfold coarseBcap coarseB Pred.Bw
  rfl

theorem mkr_bw_nonneg (F : Pred) (s : ℝ) (Zh : Config N) (J : Set ℝ) (i k : Fin N) :
    0 ≤ F.Bw s Zh J i k := by
  unfold Pred.Bw
  apply mul_nonneg
  · unfold charge scTau powScale
    positivity
  · apply integral_nonneg
    intro t
    unfold scRf powScale
    positivity

end ChaosF.S7
