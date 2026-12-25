module

public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpJet

/-!
# All-order logarithmic derivative bounds for the transported exponential datum

Given a spatial field `E` with bounded continuous spatial derivatives of every
order (`JetH unitW 0 m Pos`, all `m ≥ 1`), the logarithm of the transported
non-Gaussian density `spExpTransDens E` is
`-⟨Φ_{0,t} z⟩ - log Z`, so its derivatives in `z` are bounded uniformly on a
short time interval `[0, τ]`.  We prove the positivity-order jet of the
composed bracket `z ↦ ⟨spFlow E 0 t z⟩` by the jet-calculus chain rule of
Part D, using a variant `jet_comp_pos` of `jet_comp` that only requires the
outer map to have bounded positive-order derivatives (the bracket itself is
unbounded).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace ContDiff
open RepulsiveChaos.ExampleSplit

namespace RieszChaos.I1

open RieszChaos

/-! ## Jet composition without boundedness of the outer map -/

/-- Composition of jets when the outer map has bounded positive-order
derivatives only (`m ≥ 1`); this is the `m ≥ 1` part of `jet_comp` without
the level-zero boundedness hypothesis `hg0` on `g`. -/
theorem jet_comp_pos {ι V V' W : Type} [TopologicalSpace ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {w : V → ℝ} {w' : V' → ℝ} (hw : SlowW w) (hw' : SlowW w') {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (m : ℕ) (hm : 1 ≤ m)
    {g : V → W} (hg : JetH w β m W (fun (_ : Unit) => g)) {φ : ι → V' → V}
    (hφ : 1 ≤ m → JetH unitW β m V φ)
    (hφc : Continuous (fun p : ι × V' => φ p.1 p.2))
    (hL : ∃ L : ℝ, ∀ i y y', ‖φ i y - φ i y'‖ ≤ L * ‖y - y'‖)
    (htail : ∃ A : ℝ, ∀ i y, w (φ i y) ≤ A * w' y) :
    JetH w' β m W (fun i y => g (φ i y)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  induction k generalizing W with
  | zero =>
    have hφJ := hφ (by omega : 1 ≤ 0 + 1)
    rw [JetH.eq_def] at hg hφJ ⊢
    obtain ⟨hgc, hgd, hgb, hgj⟩ := hg
    obtain ⟨_, hφd, hφb, hφj⟩ := hφJ
    have hgc' : Continuous g :=
      hgc.comp (continuous_const.prodMk continuous_id : Continuous (fun y : V => ((), y)))
    obtain ⟨Kd, hKd⟩ := hgb
    have hgd0 : ∃ K : ℝ, ∀ y, ‖fderiv ℝ g y‖ ≤ K * w y := ⟨Kd, hKd ()⟩
    have hDc : JetH w' β 0 (V →L[ℝ] W) (fun i y => fderiv ℝ g (φ i y)) :=
      jet_comp hw hw' hβ0 hβ1 0 hgj hgd0 (fun h => absurd h (by omega)) hφc hL htail
    let B := ContinuousLinearMap.compL ℝ V' V W
    have hder (i : ι) (y : V') :
        fderiv ℝ (fun y => g (φ i y)) y =
          B (fderiv ℝ g (φ i y)) (fderiv ℝ (φ i) y) :=
      fderiv_comp y (hgd () (φ i y)) (hφd i y)
    obtain ⟨K, hK⟩ := jet_bilin_bound hw'.1 (jet_unit_slow V').1 B
      (jet_comp_bound hw hw' hgd0 htail) hφb
    refine ⟨hgc'.comp hφc, fun i y => (hgd () (φ i y)).comp y (hφd i y), ⟨K, ?_⟩, ?_⟩
    · intro i y
      rw [hder]
      simpa only [unitW, mul_one] using hK i y
    · have he : (fun y : V' => w' y * unitW y) = w' := by funext y; simp [unitW]
      have hprod := jet_prod hw' (jet_unit_slow V') hβ0 hβ1 0 B
        (jet_comp_bound hw hw' hgd0 htail) hφb hDc hφj
      rw [he] at hprod
      simpa only [hder] using hprod
  | succ k ih =>
    have hφJ := hφ (by omega : 1 ≤ (k + 1) + 1)
    have hφm : 1 ≤ k + 1 → JetH unitW β (k + 1) V φ := fun _ =>
      jet_drop_pos (jet_unit_slow V') hβ0 hβ1 (k + 1) (by omega) hφJ
    rw [JetH.eq_def] at hg hφJ ⊢
    obtain ⟨hgc, hgd, hgb, hgj⟩ := hg
    obtain ⟨_, hφd, hφb, hφj⟩ := hφJ
    have hgc' : Continuous g :=
      hgc.comp (continuous_const.prodMk continuous_id : Continuous (fun y : V => ((), y)))
    obtain ⟨Kd, hKd⟩ := hgb
    have hgd0 : ∃ K : ℝ, ∀ y, ‖fderiv ℝ g y‖ ≤ K * w y := ⟨Kd, hKd ()⟩
    have hDc : JetH w' β (k + 1) (V →L[ℝ] W) (fun i y => fderiv ℝ g (φ i y)) :=
      ih (by omega) hgj hφm
    let B := ContinuousLinearMap.compL ℝ V' V W
    have hder (i : ι) (y : V') :
        fderiv ℝ (fun y => g (φ i y)) y =
          B (fderiv ℝ g (φ i y)) (fderiv ℝ (φ i) y) :=
      fderiv_comp y (hgd () (φ i y)) (hφd i y)
    obtain ⟨K, hK⟩ := jet_bilin_bound hw'.1 (jet_unit_slow V').1 B
      (jet_comp_bound hw hw' hgd0 htail) hφb
    refine ⟨hgc'.comp hφc, fun i y => (hgd () (φ i y)).comp y (hφd i y), ⟨K, ?_⟩, ?_⟩
    · intro i y
      rw [hder]
      simpa only [unitW, mul_one] using hK i y
    · have he : (fun y : V' => w' y * unitW y) = w' := by funext y; simp [unitW]
      have hprod := jet_prod hw' (jet_unit_slow V') hβ0 hβ1 (k + 1) B
        (jet_comp_bound hw hw' hgd0 htail) hφb hDc hφj
      rw [he] at hprod
      simpa only [hder] using hprod

/-! ## Unweighted jets of the Japanese bracket -/

lemma japaneseBracket_fderiv_jet (m : ℕ) :
    JetH unitW 0 m (Phase →L[ℝ] ℝ) (fun (_ : Unit) => fderiv ℝ japaneseBracket) := by
  have hcd : ContDiff ℝ (m : ℕ∞ω) (fderiv ℝ japaneseBracket) :=
    japaneseBracket_contDiff.fderiv_right (by simp)
  have hb : ∃ K : ℝ, ∀ j ≤ m, ∀ y : Phase,
      ‖iteratedFDeriv ℝ j (fderiv ℝ japaneseBracket) y‖ ≤ K * unitW y := by
    choose C hC using fun j : ℕ => japaneseBracket_iteratedFDeriv_bound (j + 1) (Nat.succ_pos j)
    refine ⟨∑ j ∈ Finset.range (m + 1), |C j|, fun j hj y => ?_⟩
    have hle : |C j| ≤ ∑ i ∈ Finset.range (m + 1), |C i| := by
      apply Finset.single_le_sum (f := fun i => |C i|)
      · intro i _; exact abs_nonneg (C i)
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    have hnorm : ‖iteratedFDeriv ℝ j (fderiv ℝ japaneseBracket) y‖ ≤ |C j| := by
      rw [norm_iteratedFDeriv_fderiv]
      exact (hC j y).trans (le_abs_self (C j))
    calc ‖iteratedFDeriv ℝ j (fderiv ℝ japaneseBracket) y‖
        ≤ |C j| := hnorm
      _ ≤ ∑ i ∈ Finset.range (m + 1), |C i| := hle
      _ = (∑ i ∈ Finset.range (m + 1), |C i|) * unitW y := by simp [unitW]
  exact jet_of_contDiff_zero (jet_unit_slow Phase) m hcd hb

/-- The Japanese bracket satisfies unweighted jets of every positive order. -/
lemma japaneseBracket_jet (m : ℕ) (hm : 1 ≤ m) :
    JetH unitW 0 m ℝ (fun (_ : Unit) => japaneseBracket) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [JetH.eq_def]
  refine ⟨?_, fun _ => japaneseBracket_contDiff.differentiable (by simp), ⟨2, fun _ y => ?_⟩, ?_⟩
  · exact japaneseBracket_contDiff.continuous.comp continuous_snd
  · simpa only [unitW, mul_one] using japaneseBracket_fderiv_norm_le y
  · exact japaneseBracket_fderiv_jet k

/-! ## The logarithm of the transported density has unweighted jets -/

/-- `log (spExpTransDens E) = -⟨Φ_{0,t} z⟩ - log Z` has unweighted phase
jets of every positive order on `[0, τ]`, under the all-order field jet. -/
theorem spExp_logTransDens_jet {E : ℝ → Pos → Pos} {M L τ : ℝ}
    (hL0 : 0 ≤ L)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (_hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M)
    (hτ0 : 0 ≤ τ) (_hτ1 : τ ≤ 1 / 4) (_hMτ : M * τ ≤ 1 / 32)
    (hEjet : ∀ m : ℕ, 1 ≤ m →
      JetH unitW 0 m Pos (fun t : ℝ => fun x : Pos => E t x))
    (m : ℕ) (hm : 1 ≤ m) :
    JetH unitW 0 m ℝ (fun t : Set.Icc (0 : ℝ) τ => fun z : Phase =>
      Real.log (spExpTransDens E t.val z)) := by
  have hφ : CoulombCutoff.IsTimeDepFlow (spVF E) (spFlow E) :=
    spFlow_isFlow (spFlow_exists hL0 hEc hLip)
  have hflow_jet : JetH unitW 0 m Phase (fun t : Set.Icc (0 : ℝ) τ => fun z : Phase =>
      spFlow E 0 t.val z) := by
    let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) τ ×ˢ Set.Icc (0 : ℝ) τ
    have hS : Bornology.IsBounded S :=
      (Metric.isBounded_Icc (0 : ℝ) τ).prod (Metric.isBounded_Icc (0 : ℝ) τ)
    have hFjet : JetH unitW 0 m Phase (fun t : ℝ => fun z : Phase => spVF E t z) :=
      spVF_jet hm (hEjet m hm)
    have hflowS : JetH unitW 0 m Phase (fun p : S => spFlow E p.val.1 p.val.2) :=
      flow_jet (β := 0) le_rfl zero_le_one (m := m) hm hFjet hφ S hS
    let hmap : Set.Icc (0 : ℝ) τ → S := fun t =>
      ⟨(0, t.val), ⟨⟨le_rfl, hτ0⟩, t.2⟩⟩
    have hmapc : Continuous hmap := by
      apply Continuous.subtype_mk
      fun_prop
    have hre := jet_reindex (m := m) hflowS hmapc
    simpa [hmap] using hre
  have hflow_cont : Continuous (fun p : Set.Icc (0 : ℝ) τ × Phase =>
      spFlow E 0 p.1.val p.2) := by
    simpa [Function.comp_def] using spJetH_continuous hflow_jet
  obtain ⟨Lφ, hLφ0, hLφ⟩ := sp_flow_lipschitz_initial (E := E) (L := L) (τ := τ)
    hL0 hEc hLip hτ0
  have hcomp : JetH unitW 0 m ℝ (fun t : Set.Icc (0 : ℝ) τ => fun z : Phase =>
      japaneseBracket (spFlow E 0 t.val z)) :=
    jet_comp_pos (w := unitW) (w' := unitW) (jet_unit_slow Phase) (jet_unit_slow Phase)
      (β := 0) le_rfl zero_le_one m hm (japaneseBracket_jet m hm)
      (fun _ => hflow_jet) hflow_cont ⟨Lφ, fun i y y' => hLφ i.val i.2 y y'⟩
      ⟨1, fun _ _ => by simp [unitW]⟩
  have hneg : JetH unitW 0 m ℝ (fun t : Set.Icc (0 : ℝ) τ => fun z : Phase =>
      -japaneseBracket (spFlow E 0 t.val z)) :=
    jet_postcomp m (-ContinuousLinearMap.id ℝ ℝ) hcomp
  have hsum := jet_add m hneg
    (jet_const_unit (β := 0) m (-(Real.log (∫ w : Phase, spExpRaw w))))
  have hfun : (fun t : Set.Icc (0 : ℝ) τ => fun z : Phase =>
      Real.log (spExpTransDens E t.val z)) =
      fun t : Set.Icc (0 : ℝ) τ => fun z : Phase =>
        (-japaneseBracket (spFlow E 0 t.val z)) +
          (-(Real.log (∫ w : Phase, spExpRaw w))) := by
    funext t z
    unfold spExpTransDens
    rw [log_spExpDatum_eq]
    ring
  rwa [hfun]

/-- **All-order logarithmic derivative bounds** for the transported
non-Gaussian density under an all-order jet of the given field. -/
theorem spExpTransDens_uniformLogDerivativeBounds_of_jet {E : ℝ → Pos → Pos} {M L τ : ℝ}
    (hL0 : 0 ≤ L)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 4) (hMτ : M * τ ≤ 1 / 32)
    (hEjet : ∀ m : ℕ, 1 ≤ m →
      JetH unitW 0 m Pos (fun t : ℝ => fun x : Pos => E t x)) :
    UniformLogDerivativeBounds (τ - 1) (spExpTransDens E) := by
  have hIcc : profileTimeInterval (τ - 1) = Set.Icc 0 τ := by
    unfold profileTimeInterval
    congr 2
    ring
  refine ⟨fun n hn => ?_⟩
  obtain ⟨-, ⟨K, hK⟩, -, -⟩ :=
    jet_to_contDiff (m := n)
      (spExp_logTransDens_jet hL0 hEc hLip hM hτ0 hτ1 hMτ hEjet n hn)
  refine ⟨max K 0, le_max_right _ _, fun t ht z => ?_⟩
  rw [hIcc] at ht
  have h := hK ⟨t, ht⟩ z n hn le_rfl
  calc ‖iteratedFDeriv ℝ n (fun z' : Phase => Real.log (spExpTransDens E t z')) z‖
      ≤ K * unitW z := h
    _ = K := by simp [unitW]
    _ ≤ max K 0 := le_max_left _ _

end RieszChaos.I1
