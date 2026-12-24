module

public import ChaosF.Section6.Proofs.OffsetDensity
public import ChaosF.Section2.LikelihoodDefs

/-! # Part F, Section 6: from coarse marks and offsets to the array (`offsets_to_product`, L5375-5384)

Route.  Tonelli with densities.  The product law of the array is `Z ↦ ∏ f(Z_i)` (Lebesgue measure).  Inserting
`1 = ∫ ∏ ψ(ξ_i) dξ` and translating `Z = shift Zh ξ` (for fixed `ξ` a translation of `Config N`) turns the mass of the
bad set into `∫ dZh ∏ hatDens(Zh_i) · (Measure.pi offLaw(Zh))(A_Zh)`, where `A_Zh = {ξ | shift Zh ξ is bad}`
(`ψ(ξ_i) f(shift) = hatDens(Zh_i) · offDens(Zh_i, ξ_i)`).  On the coarse event `Gh` the inner measure is at most
`e^{-a p}` (the offsets are in the unit ball a.s., and inside the unit ball a bad `ξ` is outside `G`); elsewhere it is at
most `1`.  Since `hatLaw` is a probability, the total is at most `2 e^{-a p}`.
Helper names carry the prefix `op_`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal
open ChaosF ChaosF.S6

namespace ChaosF.Proofs

theorem op_lint_pi {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ] :
    ∀ (n : ℕ) (h : Fin n → α → ℝ≥0∞), (∀ i, Measurable (h i)) →
      ∫⁻ x, ∏ i, h i (x i) ∂(Measure.pi fun _ : Fin n => μ) = ∏ i, ∫⁻ z, h i z ∂μ := by
  intro n
  induction n with
  | zero => intro h _; simp
  | succ m ih =>
    intro h hm
    have hsplit : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => α) (Fin.last m))
        (Measure.pi fun _ : Fin (m + 1) => μ) (μ.prod (Measure.pi fun _ : Fin m => μ)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) (Fin.last m)
    let G : α × (Fin m → α) → ℝ≥0∞ :=
      fun p => h (Fin.last m) p.1 * ∏ j : Fin m, h (Fin.castSucc j) (p.2 j)
    have hGm : Measurable G := by
      refine ((hm _).comp measurable_fst).mul ?_
      exact Finset.measurable_prod _ (fun j _ => (hm _).comp ((measurable_pi_apply j).comp measurable_snd))
    have hG : ∀ x : Fin (m + 1) → α, ∏ i, h i (x i) =
        G (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => α) (Fin.last m) x) := by
      intro x
      rw [Fin.prod_univ_castSucc]
      simp [G, MeasurableEquiv.piFinSuccAbove_apply, mul_comm, Fin.init]
    have hm1 : Measurable (fun z : α => h (Fin.last m) z) := hm _
    have hm2 : Measurable (fun y : Fin m → α => ∏ j : Fin m, h (Fin.castSucc j) (y j)) :=
      Finset.measurable_prod _ (fun j _ => (hm _).comp (measurable_pi_apply j))
    calc ∫⁻ x, ∏ i, h i (x i) ∂(Measure.pi fun _ : Fin (m + 1) => μ)
        = ∫⁻ x, G (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => α) (Fin.last m) x)
            ∂(Measure.pi fun _ : Fin (m + 1) => μ) := lintegral_congr fun x => hG x
      _ = ∫⁻ p, G p ∂(μ.prod (Measure.pi fun _ : Fin m => μ)) := hsplit.lintegral_comp hGm
      _ = (∫⁻ z, h (Fin.last m) z ∂μ) * ∫⁻ y, ∏ j : Fin m, h (Fin.castSucc j) (y j)
            ∂(Measure.pi fun _ : Fin m => μ) :=
          lintegral_prod_mul hm1.aemeasurable hm2.aemeasurable
      _ = (∫⁻ z, h (Fin.last m) z ∂μ) * ∏ j : Fin m, ∫⁻ z, h (Fin.castSucc j) z ∂μ := by
          rw [ih (fun j => h (Fin.castSucc j)) (fun j => hm _)]
      _ = ∏ i, ∫⁻ z, h i z ∂μ := by rw [Fin.prod_univ_castSucc]; ring

theorem op_pi_withDensity {N : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ]
    (g : Fin N → α → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) (hfin : ∀ i, ∫⁻ z, g i z ∂μ ≠ ∞) :
    Measure.pi (fun i => μ.withDensity (g i)) =
      (Measure.pi fun _ : Fin N => μ).withDensity (fun x => ∏ i, g i (x i)) := by
  have : ∀ i, IsFiniteMeasure (μ.withDensity (g i)) := fun i => isFiniteMeasure_withDensity (hfin i)
  refine Measure.pi_eq fun s hs => ?_
  have hbox : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hbox, ← lintegral_indicator hbox]
  have hind : (Set.univ.pi s).indicator (fun x : Fin N → α => ∏ i, g i (x i)) =
      fun x => ∏ i, (s i).indicator (g i) (x i) := by
    funext x
    by_cases hx : ∀ i, x i ∈ s i
    · rw [Set.indicator_of_mem (Set.mem_univ_pi.2 hx)]
      exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hx i) (g i)).symm
    · rw [Set.indicator_of_notMem (fun h => hx (fun i => Set.mem_univ_pi.1 h i))]
      push Not at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [hind, op_lint_pi μ N (fun i => (s i).indicator (g i)) (fun i => (hg i).indicator (hs i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [lintegral_indicator (hs i), withDensity_apply _ (hs i)]

theorem op_lint_ne_top {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ≥0∞}
    (h : (μ.withDensity g) univ = 1) : ∫⁻ z, g z ∂μ ≠ ∞ := by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  intro h'
  rw [h'] at h
  exact ENNReal.top_ne_one h

theorem op_translate {N : ℕ} (r : ℝ) (ξ : Fin N → Pos) (G : (Fin N → Phase) → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ Z, G Z = ∫⁻ Zh : Fin N → Phase, G (fun i => ((Zh i).1 - r • ξ i, (Zh i).2)) := by
  have hP : (volume : Measure Phase).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]; infer_instance
  let c : Fin N → Phase := fun i => (-(r • ξ i), (0 : Pos))
  have hmp : MeasurePreserving (fun Zh : Fin N → Phase => fun i => Zh i + c i)
      (Measure.pi fun _ : Fin N => (volume : Measure Phase)) (Measure.pi fun _ : Fin N => (volume : Measure Phase)) :=
    measurePreserving_pi _ _ (fun i => measurePreserving_add_right volume (c i))
  rw [volume_pi, ← hmp.lintegral_comp hG]
  refine lintegral_congr fun Zh => ?_
  congr 1
  funext i
  simp [c, Prod.ext_iff, sub_eq_add_neg]

theorem op_unit_ae {N : ℕ} {ν : Fin N → Measure Pos} [∀ i, IsProbabilityMeasure (ν i)]
    (h : ∀ i, ν i {x | 1 < ‖x‖} = 0) : ∀ᵐ ξ ∂(Measure.pi ν), ∀ i, ‖ξ i‖ ≤ 1 := by
  rw [ae_all_iff]
  intro i
  have hi : ∀ᵐ x ∂(ν i), ‖x‖ ≤ 1 := ae_iff.mpr (by simpa only [not_le] using h i)
  exact (measurePreserving_eval ν i).quasiMeasurePreserving.ae hi

theorem op_ofReal_factor {p q h : ℝ} (hp : 0 ≤ p) (hh : 0 < h) :
    ENNReal.ofReal p * ENNReal.ofReal q = ENNReal.ofReal h * ENNReal.ofReal (p * q / h) := by
  rw [← ENNReal.ofReal_mul hh.le, ← ENNReal.ofReal_mul hp]
  congr 1
  field_simp

theorem op_prod_psi_one {N : ℕ} (ψ : Pos → ℝ) (hψi : Integrable ψ) (hψnn : ∀ x, 0 ≤ ψ x)
    (hψint : ∫ x, ψ x = 1) (hψm : Measurable ψ) :
    ∫⁻ ξ : Fin N → Pos, ∏ i, ENNReal.ofReal (ψ (ξ i)) = 1 := by
  have h1 : ∫⁻ z, ENNReal.ofReal (ψ z) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hψi (ae_of_all _ hψnn), hψint, ENNReal.ofReal_one]
  have hu : (volume.withDensity fun z => ENNReal.ofReal (ψ z)) univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h1]
  have key := op_pi_withDensity (N := N) (volume : Measure Pos) (fun _ z => ENNReal.ofReal (ψ z))
    (fun _ => ENNReal.measurable_ofReal.comp hψm) (fun _ => op_lint_ne_top hu)
  have h2 : (Measure.pi fun _ : Fin N => (volume.withDensity fun z => ENNReal.ofReal (ψ z))) univ = 1 := by
    rw [Measure.pi_univ]; simp [hu]
  rw [key] at h2
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h2
  exact h2

theorem offsets_to_product_proof (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ a : ℝ, ∀ Q : Config N → (Fin N → Pos) → Prop, F.OffGood N s a Q →
      ∀ Q' : Config N → Prop, (∀ Zh ξ, (∀ l, ‖ξ l‖ ≤ 1) → Q Zh ξ → Q' (shift Zh ξ)) → (MeasurableSet {Z | Q' Z}) → SampleGood a 2 (productLaw F.E.f s N) {Z | Q' Z} := by
  obtain ⟨C, _, N₀, hdens⟩ := offset_density_proof P hP Bs T pad Cf cf
  have hσ : SigmaFinite (volume : Measure Phase) := by rw [Measure.volume_eq_prod]; infer_instance
  refine ⟨N₀, fun F N s hN hS a Q hQ Q' hQ'' hQ'm => ?_⟩
  obtain ⟨hHprob, hOprob, hOunit, hpos⟩ := hdens F N s hN hS
  have hD : ∀ z, 0 < F.hatDens N s z := fun z => (hpos z).1
  obtain ⟨G, hGm, hGQ, Gh, hGh, hGhb, hGin⟩ := hQ
  have hd : ChaosData T pad Cf cf F.E.f := by rw [← hS.time]; exact hS.env.data
  have hθT : F.θ ≤ T := by
    have h := hS.ok.stop
    rw [hS.time] at h
    exact h
  have hsI : s ∈ Icc (0 : ℝ) T := ⟨le_trans hS.ok.start hS.mem.1, le_trans hS.mem.2 hθT⟩
  have hpad : 0 < pad := hd.pad_pos
  have hsW : s ∈ paddedWindow T pad := by
    simp only [paddedWindow, Set.mem_Ioo]
    constructor <;> linarith [hsI.1, hsI.2]
  have hfc : Continuous (F.E.f s) := od_slice_cont hd hsW
  have hfm : Measurable (F.E.f s) := hfc.measurable
  have hfpos : ∀ z, 0 < F.E.f s z := fun z => hd.positive s hsW z
  have hfint : Integrable (F.E.f s) := (hd.probability s hsW).1
  have hfone : ∫ z, F.E.f s z = 1 := (hd.probability s hsW).2
  have hPF : F.P = P := hS.prof
  have hψB : IsBump 1 F.P.ψ := by rw [hPF]; exact hP.ψ
  have hψc : Continuous F.P.ψ := hψB.smooth.continuous
  have hψm : Measurable F.P.ψ := hψc.measurable
  have hψnn : ∀ x, 0 ≤ F.P.ψ x := hψB.nonneg
  have hψint : ∫ x, F.P.ψ x = 1 := hψB.one
  have hψcs : HasCompactSupport F.P.ψ := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : Pos) 1)
    intro x hx
    apply hψB.support x
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact hx
  have hψi : Integrable F.P.ψ := od_weight_int hψc hψcs
  have hpsim : Measurable (fun ξ : Fin N → Pos => ∏ i, ENNReal.ofReal (F.P.ψ (ξ i))) :=
    Finset.measurable_prod _ fun i _ => (ENNReal.measurable_ofReal.comp hψm).comp (measurable_pi_apply i)
  -- measurability of the coarse and offset densities
  have hjoint : Continuous (fun p : Phase × Pos => F.P.ψ p.2 * F.E.f s (p.1.1 - scRf N • p.2, p.1.2)) := by
    have h1 : Continuous (fun p : Phase × Pos => F.P.ψ p.2) := hψc.comp continuous_snd
    have h2 : Continuous (fun p : Phase × Pos => F.E.f s (p.1.1 - scRf N • p.2, p.1.2)) :=
      hfc.comp (by fun_prop)
    exact h1.mul h2
  have hhatm : Measurable (F.hatDens N s) := (hjoint.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Pos))).measurable
  have hoffm : ∀ z, Measurable (fun ξ : Pos => ENNReal.ofReal (F.offDens N s z ξ)) := by
    intro z
    have hc : Continuous (fun ξ : Pos => F.P.ψ ξ * F.E.f s (z.1 - scRf N • ξ, z.2) / F.hatDens N s z) :=
      (hψc.mul (od_shift_cont hfc (scRf N) z)).div_const _
    exact ENNReal.measurable_ofReal.comp hc.measurable
  have hshm : ∀ Zh : Config N, Measurable (fun ξ : Fin N → Pos => shift Zh ξ) := by
    intro Zh
    unfold shift
    fun_prop
  have hsj : Measurable (fun p : (Fin N → Pos) × Config N => shift p.2 p.1) := by
    unfold shift
    fun_prop
  -- the set and the density of the product law
  have hf1 : ∫⁻ z, ENNReal.ofReal (F.E.f s z) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hfint (ae_of_all _ (fun z => (hfpos z).le)), hfone,
      ENNReal.ofReal_one]
  have hμ : productLaw F.E.f s N = (volume : Measure (Config N)).withDensity
      (fun Z => ∏ i, ENNReal.ofReal (F.E.f s (Z i))) := by
    rw [volume_pi]
    exact op_pi_withDensity (N := N) (volume : Measure Phase) (fun _ z => ENNReal.ofReal (F.E.f s z))
      (fun _ => ENNReal.measurable_ofReal.comp hfm) (fun _ => by rw [hf1]; exact ENNReal.one_ne_top)
  refine ⟨hQ'm, ?_⟩
  rw [hμ]
  set Sc : Set (Config N) := {Z | Q' Z}ᶜ with hScdef
  have hSc : MeasurableSet Sc := hQ'm.compl
  have hG0m : Measurable (fun Z : Config N => ∏ i, ENNReal.ofReal (F.E.f s (Z i))) :=
    Finset.measurable_prod _ fun i _ => ENNReal.measurable_ofReal.comp (hfm.comp (measurable_pi_apply i))
  have hHfm : Measurable (Sc.indicator (fun Z : Config N => ∏ i, ENNReal.ofReal (F.E.f s (Z i)))) :=
    hG0m.indicator hSc
  have hshZ : ∀ ξ : Fin N → Pos, Measurable (fun Zh : Config N => shift Zh ξ) := by
    intro ξ
    unfold shift
    fun_prop
  -- Stage B: insert the normalised offset density, then translate
  have hB : ∫⁻ Z, Sc.indicator (fun Z : Config N => ∏ i, ENNReal.ofReal (F.E.f s (Z i))) Z =
      ∫⁻ ξ : Fin N → Pos, (∏ i, ENNReal.ofReal (F.P.ψ (ξ i))) *
        ∫⁻ Z, Sc.indicator (fun Z : Config N => ∏ i, ENNReal.ofReal (F.E.f s (Z i))) Z := by
    rw [lintegral_mul_const _ hpsim, op_prod_psi_one (N := N) F.P.ψ hψi hψnn hψint hψm, one_mul]
  have hB' : ∫⁻ Z, Sc.indicator (fun Z : Config N => ∏ i, ENNReal.ofReal (F.E.f s (Z i))) Z =
      ∫⁻ ξ : Fin N → Pos, ∫⁻ Zh : Config N, (∏ i, ENNReal.ofReal (F.P.ψ (ξ i))) *
        Sc.indicator (fun Z : Config N => ∏ i, ENNReal.ofReal (F.E.f s (Z i))) (shift Zh ξ) := by
    rw [hB]
    refine lintegral_congr fun ξ => ?_
    rw [op_translate (scRf N) ξ _ hHfm]
    exact (lintegral_const_mul _ (hHfm.comp (hshZ ξ))).symm
  have hjm : Measurable (fun p : (Fin N → Pos) × Config N =>
      (∏ i, ENNReal.ofReal (F.P.ψ (p.1 i))) *
        Sc.indicator (fun Z : Config N => ∏ i, ENNReal.ofReal (F.E.f s (Z i))) (shift p.2 p.1)) :=
    (hpsim.comp measurable_fst).mul (hHfm.comp hsj)
  have hswap : ∫⁻ ξ : Fin N → Pos, ∫⁻ Zh : Config N, (∏ i, ENNReal.ofReal (F.P.ψ (ξ i))) *
        Sc.indicator (fun Z : Config N => ∏ i, ENNReal.ofReal (F.E.f s (Z i))) (shift Zh ξ) =
      ∫⁻ Zh : Config N, ∫⁻ ξ : Fin N → Pos, (∏ i, ENNReal.ofReal (F.P.ψ (ξ i))) *
        Sc.indicator (fun Z : Config N => ∏ i, ENNReal.ofReal (F.E.f s (Z i))) (shift Zh ξ) :=
    lintegral_lintegral_swap (μ := (volume : Measure (Fin N → Pos))) (ν := (volume : Measure (Config N)))
      hjm.aemeasurable
  -- Stage E: for fixed coarse marks, the inner integral is the density of the offsets on the bad set
  have hE : ∀ Zh : Config N, ∫⁻ ξ : Fin N → Pos, (∏ i, ENNReal.ofReal (F.P.ψ (ξ i))) *
        Sc.indicator (fun Z : Config N => ∏ i, ENNReal.ofReal (F.E.f s (Z i))) (shift Zh ξ) =
      (∏ i, ENNReal.ofReal (F.hatDens N s (Zh i))) *
        (Measure.pi fun i => F.offLaw N s (Zh i)) ((fun ξ => shift Zh ξ) ⁻¹' Sc) := by
    intro Zh
    have hAm : MeasurableSet ((fun ξ => shift Zh ξ) ⁻¹' Sc) := hSc.preimage (hshm Zh)
    have hpt : ∀ ξ : Fin N → Pos, (∏ i, ENNReal.ofReal (F.P.ψ (ξ i))) *
        Sc.indicator (fun Z : Config N => ∏ i, ENNReal.ofReal (F.E.f s (Z i))) (shift Zh ξ) =
        ((fun ξ => shift Zh ξ) ⁻¹' Sc).indicator (fun ξ => (∏ i, ENNReal.ofReal (F.hatDens N s (Zh i))) *
          ∏ i, ENNReal.ofReal (F.offDens N s (Zh i) (ξ i))) ξ := by
      intro ξ
      by_cases hξ : shift Zh ξ ∈ Sc
      · have hξ' : ξ ∈ (fun ξ => shift Zh ξ) ⁻¹' Sc := hξ
        rw [Set.indicator_of_mem hξ', Set.indicator_of_mem hξ, ← Finset.prod_mul_distrib,
          ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => op_ofReal_factor (hψnn _) (hD _)
      · have hξ' : ξ ∉ (fun ξ => shift Zh ξ) ⁻¹' Sc := hξ
        rw [Set.indicator_of_notMem hξ', Set.indicator_of_notMem hξ, mul_zero]
    have hfinO : ∀ i, ∫⁻ ξ, ENNReal.ofReal (F.offDens N s (Zh i) ξ) ≠ ⊤ := fun i =>
      op_lint_ne_top (μ := volume) (g := fun ξ => ENNReal.ofReal (F.offDens N s (Zh i) ξ))
        (show F.offLaw N s (Zh i) Set.univ = 1 from by haveI := hOprob (Zh i); exact measure_univ)
    have hoff : (Measure.pi fun i => F.offLaw N s (Zh i)) =
        (volume : Measure (Fin N → Pos)).withDensity
          (fun ξ => ∏ i, ENNReal.ofReal (F.offDens N s (Zh i) (ξ i))) := by
      rw [volume_pi]
      exact op_pi_withDensity (N := N) (volume : Measure Pos) (fun i ξ => ENNReal.ofReal (F.offDens N s (Zh i) ξ))
        (fun i => hoffm (Zh i)) hfinO
    have hprodo : Measurable (fun ξ : Fin N → Pos => ∏ i, ENNReal.ofReal (F.offDens N s (Zh i) (ξ i))) :=
      Finset.measurable_prod _ fun i _ => (hoffm (Zh i)).comp (measurable_pi_apply i)
    rw [lintegral_congr hpt, lintegral_indicator hAm, lintegral_const_mul _ hprodo]
    congr 1
    rw [hoff, withDensity_apply _ hAm]
  -- Stage G: the mass of the bad set
  have hmain : (volume : Measure (Config N)).withDensity
      (fun Z : Config N => ∏ i, ENNReal.ofReal (F.E.f s (Z i))) Sc =
      ∫⁻ Zh : Config N, (∏ i, ENNReal.ofReal (F.hatDens N s (Zh i))) *
        (Measure.pi fun i => F.offLaw N s (Zh i)) ((fun ξ => shift Zh ξ) ⁻¹' Sc) := by
    rw [withDensity_apply _ hSc, ← lintegral_indicator hSc, hB', hswap]
    exact lintegral_congr hE
  set δ : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-a * likelihoodScale N)) with hδdef
  have hPm : Measurable (fun Zh : Config N => ∏ i, ENNReal.ofReal (F.hatDens N s (Zh i))) :=
    Finset.measurable_prod _ fun i _ => (ENNReal.measurable_ofReal.comp hhatm).comp (measurable_pi_apply i)
  have hatEq : (Measure.pi fun _ : Fin N => F.hatLaw N s) =
      (volume : Measure (Config N)).withDensity (fun Zh : Config N => ∏ i, ENNReal.ofReal (F.hatDens N s (Zh i))) := by
    rw [volume_pi]
    haveI := hHprob
    exact op_pi_withDensity (N := N) (volume : Measure Phase) (fun _ z => ENNReal.ofReal (F.hatDens N s z))
      (fun _ => ENNReal.measurable_ofReal.comp hhatm)
      (fun _ => op_lint_ne_top (μ := volume) (g := fun z => ENNReal.ofReal (F.hatDens N s z))
        (show F.hatLaw N s Set.univ = 1 from measure_univ))
  have hPint : ∫⁻ Zh : Config N, ∏ i, ENNReal.ofReal (F.hatDens N s (Zh i)) = 1 := by
    have h1 : (Measure.pi fun _ : Fin N => F.hatLaw N s) Set.univ = 1 := by
      haveI := hHprob
      rw [Measure.pi_univ]
      simp
    rw [hatEq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    exact h1
  have hGind : ∫⁻ Zh : Config N, Ghᶜ.indicator (fun Zh : Config N => ∏ i, ENNReal.ofReal (F.hatDens N s (Zh i))) Zh =
      (Measure.pi fun _ : Fin N => F.hatLaw N s) Ghᶜ := by
    rw [hatEq, withDensity_apply _ hGh.compl, lintegral_indicator hGh.compl]
  -- the inner measure of the bad set, for each coarse mark
  have hPbar : ∀ Zh : Config N, (Measure.pi fun i => F.offLaw N s (Zh i)) ((fun ξ => shift Zh ξ) ⁻¹' Sc) ≤
      δ + Ghᶜ.indicator (fun _ : Config N => (1 : ℝ≥0∞)) Zh := by
    intro Zh
    haveI : ∀ i, IsProbabilityMeasure (F.offLaw N s (Zh i)) := fun i => hOprob (Zh i)
    by_cases hZ : Zh ∈ Gh
    · have hn : Zh ∉ Ghᶜ := fun h => h hZ
      rw [Set.indicator_of_notMem hn, add_zero]
      have hae : ((fun ξ => shift Zh ξ) ⁻¹' Sc) ≤ᵐ[Measure.pi fun i => F.offLaw N s (Zh i)]
          {ξ | (Zh, ξ) ∉ G} := by
        filter_upwards [op_unit_ae (ν := fun i => F.offLaw N s (Zh i)) (fun i => hOunit (Zh i))] with ξ hξ hAξ
        show (Zh, ξ) ∉ G
        intro hGξ
        have hAξ' : ¬ Q' (shift Zh ξ) := hAξ
        exact hAξ' (hQ'' Zh ξ hξ (hGQ _ hGξ))
      exact le_trans (measure_mono_ae hae) (hGin Zh hZ)
    · have hm : Zh ∈ Ghᶜ := hZ
      rw [Set.indicator_of_mem hm]
      exact le_trans prob_le_one le_add_self
  have hbound : ∀ Zh : Config N, (∏ i, ENNReal.ofReal (F.hatDens N s (Zh i))) *
      (Measure.pi fun i => F.offLaw N s (Zh i)) ((fun ξ => shift Zh ξ) ⁻¹' Sc) ≤
      δ * (∏ i, ENNReal.ofReal (F.hatDens N s (Zh i))) +
        Ghᶜ.indicator (fun Zh : Config N => ∏ i, ENNReal.ofReal (F.hatDens N s (Zh i))) Zh := by
    intro Zh
    calc _ ≤ (∏ i, ENNReal.ofReal (F.hatDens N s (Zh i))) * (δ + Ghᶜ.indicator (fun _ : Config N => (1 : ℝ≥0∞)) Zh) :=
          mul_le_mul_of_nonneg_left (hPbar Zh) (by positivity)
      _ = δ * (∏ i, ENNReal.ofReal (F.hatDens N s (Zh i))) +
          Ghᶜ.indicator (fun Zh : Config N => ∏ i, ENNReal.ofReal (F.hatDens N s (Zh i))) Zh := by
        by_cases hZ : Zh ∈ Gh
        · have hn : Zh ∉ Ghᶜ := fun h => h hZ
          rw [Set.indicator_of_notMem hn, Set.indicator_of_notMem hn]
          ring
        · have hm : Zh ∈ Ghᶜ := hZ
          rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
          ring
  have hmeasP : Measurable (fun Zh : Config N => δ * ∏ i, ENNReal.ofReal (F.hatDens N s (Zh i))) :=
    measurable_const.mul hPm
  calc (volume : Measure (Config N)).withDensity (fun Z : Config N => ∏ i, ENNReal.ofReal (F.E.f s (Z i))) Sc
      = ∫⁻ Zh : Config N, (∏ i, ENNReal.ofReal (F.hatDens N s (Zh i))) *
          (Measure.pi fun i => F.offLaw N s (Zh i)) ((fun ξ => shift Zh ξ) ⁻¹' Sc) := hmain
    _ ≤ ∫⁻ Zh : Config N, (δ * (∏ i, ENNReal.ofReal (F.hatDens N s (Zh i))) +
          Ghᶜ.indicator (fun Zh : Config N => ∏ i, ENNReal.ofReal (F.hatDens N s (Zh i))) Zh) :=
        lintegral_mono hbound
    _ = δ * (∫⁻ Zh : Config N, ∏ i, ENNReal.ofReal (F.hatDens N s (Zh i))) +
          (∫⁻ Zh : Config N, Ghᶜ.indicator (fun Zh : Config N => ∏ i, ENNReal.ofReal (F.hatDens N s (Zh i))) Zh) := by
        rw [lintegral_add_left hmeasP, lintegral_const_mul _ hPm]
    _ = δ * 1 + (Measure.pi fun _ : Fin N => F.hatLaw N s) Ghᶜ := by rw [hPint, hGind]
    _ ≤ δ + δ := by rw [mul_one]; exact add_le_add le_rfl hGhb
    _ = ENNReal.ofReal (2 * Real.exp (-a * likelihoodScale N)) := by
        rw [hδdef, ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        congr 1
        ring

end ChaosF.Proofs
