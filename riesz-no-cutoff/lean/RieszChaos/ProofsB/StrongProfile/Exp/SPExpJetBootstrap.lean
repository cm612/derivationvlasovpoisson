module

public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpFixedC1
public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpJet

/-!
# Exponential-weight phase jets of `spExpTransDens` from a finite jet of `E`

If the spatial field `E` has `JetH unitW 0 m` for a single `m ≥ 1`, then the
transported non-Gaussian density `spExpTransDens E` has exponential-weight
phase jets of order `m`: `JetH (expW (1/6)) 0 m`.  This is the
exponential-weight counterpart of the polynomial-weight statement proved
inside `spExpTransDens_uniformSchwartz_of_jet`; exponential decay is what
makes the marginal convolution bounds uniform in `x`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace ContDiff
open RepulsiveChaos.ExampleSplit

namespace RieszChaos.I1

open RieszChaos

lemma slowW_expW {c : ℝ} (hc : 0 ≤ c) : SlowW (expW (V := Phase) c) := by
  constructor
  · intro y
    exact (Real.exp_pos _).le
  · refine ⟨Real.exp c, fun y y' hy => ?_⟩
    simp only [expW]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : ‖y‖ ≤ ‖y'‖ + 1 := by
      have h := norm_add_le y' (y - y')
      have h2 : y' + (y - y') = y := by abel
      have h3 : ‖y - y'‖ ≤ 1 := hy
      rw [h2] at h
      linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hc]

/-- Exponential-weight jet of the datum. -/
lemma spExpDatum_jet_expW (m : ℕ) :
    JetH (expW 1 : Phase → ℝ) 0 m ℝ (fun (_ : Unit) => spExpDatum) := by
  refine jet_of_contDiff_zero (slowW_expW (by norm_num : (0 : ℝ) ≤ 1)) m
    (spExpDatum_contDiff_nat m) ?_
  choose C hC0 hC using fun j : ℕ => spExpDatum_iteratedFDeriv_bound j
  refine ⟨∑ j ∈ Finset.range (m + 1), C j, fun j hj z => ?_⟩
  have h1 := hC j z
  have h2 : Real.exp (-japaneseBracket z) ≤ Real.exp (-‖z‖) := by
    apply Real.exp_le_exp.mpr
    have h := norm_le_japaneseBracket z
    linarith
  have hCjle : C j ≤ ∑ i ∈ Finset.range (m + 1), C i := by
    refine Finset.single_le_sum (f := C) (fun i _ => hC0 i) ?_
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  calc ‖iteratedFDeriv ℝ j spExpDatum z‖
      ≤ C j * Real.exp (-japaneseBracket z) := h1
    _ ≤ C j * Real.exp (-1 * ‖z‖) :=
        mul_le_mul_of_nonneg_left (by simpa [expW] using h2) (hC0 j)
    _ ≤ (∑ i ∈ Finset.range (m + 1), C i) * Real.exp (-1 * ‖z‖) :=
        mul_le_mul_of_nonneg_right (by simpa using hCjle) (Real.exp_pos _).le

/-- The flow does not increase the exponential weight `expW 1` beyond a
multiple of `expW (1/6)`. -/
lemma spExp_flow_expW_le {E : ℝ → Pos → Pos} {M L τ : ℝ}
    (hL0 : 0 ≤ L)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M)
    (hτ1 : τ ≤ 1 / 4) (hMτ : M * τ ≤ 1 / 32) :
    ∃ A : ℝ, ∀ t ∈ Set.Icc 0 τ, ∀ z : Phase,
      expW 1 (spFlow E 0 t z) ≤ A * expW (1 / 6 : ℝ) z := by
  refine ⟨Real.exp (1 / 2), fun t ht z => ?_⟩
  have hge := spExp_flow_jb_ge (E := E) (M := M) (L := L) (τ := τ)
    hL0 hEc hLip hM hτ1 hMτ ht.1 ht.2 z
  have hle := japaneseBracket_le_one_add_two_norm (spFlow E 0 t z)
  have hnorm : ‖z‖ ≤ japaneseBracket z := norm_le_japaneseBracket z
  have hexp : -(1 : ℝ) * ‖spFlow E 0 t z‖ ≤ 1 / 2 + -(1 / 6 : ℝ) * ‖z‖ := by
    have h1 : (1 / 3 : ℝ) * japaneseBracket z ≤ 1 + 2 * ‖spFlow E 0 t z‖ := by
      have := hge
      linarith
    have h2 : (1 / 3 : ℝ) * ‖z‖ ≤ (1 / 3 : ℝ) * japaneseBracket z := by linarith
    linarith
  simp only [expW]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith

/-- **Exponential-weight phase jets of the transported density** from a
finite-order spatial jet of the field. -/
lemma spExpTransDens_jet_exp {E : ℝ → Pos → Pos} {M L τ : ℝ}
    (hL0 : 0 ≤ L)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 4) (hMτ : M * τ ≤ 1 / 32)
    {m : ℕ} (hm : 1 ≤ m)
    (hEjet : JetH unitW 0 m Pos (fun t : ℝ => fun x : Pos => E t x)) :
    JetH (expW (1 / 6 : ℝ) : Phase → ℝ) 0 m ℝ
      (fun t : Set.Icc 0 τ => fun z : Phase => spExpTransDens E t.val z) := by
  have hφ : CoulombCutoff.IsTimeDepFlow (spVF E) (spFlow E) :=
    spFlow_isFlow (spFlow_exists hL0 hEc hLip)
  obtain ⟨Lφ, hLφ0, hLφ⟩ := sp_flow_lipschitz_initial (E := E) (L := L) (τ := τ)
    hL0 hEc hLip hτ0
  have hflow_jet : JetH unitW 0 m Phase (fun t : Set.Icc (0 : ℝ) τ => fun z : Phase =>
      spFlow E 0 t.val z) := by
    let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) τ ×ˢ Set.Icc (0 : ℝ) τ
    have hS : Bornology.IsBounded S :=
      (Metric.isBounded_Icc (0 : ℝ) τ).prod (Metric.isBounded_Icc (0 : ℝ) τ)
    have hFjet : JetH unitW 0 m Phase (fun t : ℝ => fun z : Phase => spVF E t z) :=
      spVF_jet hm hEjet
    have hflowS : JetH unitW 0 m Phase (fun p : S =>
        spFlow E p.val.1 p.val.2) :=
      flow_jet (β := 0) le_rfl zero_le_one (m := m) hm hFjet hφ S hS
    let hmap : Set.Icc (0 : ℝ) τ → S := fun t =>
      ⟨(0, t.val), ⟨⟨le_rfl, hτ0⟩, t.2⟩⟩
    have hmapc : Continuous hmap := by
      apply Continuous.subtype_mk
      fun_prop
    have hre := jet_reindex (m := m) hflowS hmapc
    simpa [hmap] using hre
  have hdatum : JetH (expW 1 : Phase → ℝ) 0 m ℝ (fun (_ : Unit) => spExpDatum) :=
    spExpDatum_jet_expW m
  have hdatum0 : ∃ K : ℝ, ∀ y : Phase, ‖spExpDatum y‖ ≤ K * expW 1 y := by
    obtain ⟨C1, hC10, hC1⟩ := spExpDatum_iteratedFDeriv_bound 0
    refine ⟨C1, fun z => ?_⟩
    have h := hC1 z
    rw [norm_iteratedFDeriv_zero] at h
    have h2 : Real.exp (-japaneseBracket z) ≤ Real.exp (-1 * ‖z‖) := by
      apply Real.exp_le_exp.mpr
      have := norm_le_japaneseBracket z
      linarith
    simp only [expW]
    calc ‖spExpDatum z‖ ≤ C1 * Real.exp (-japaneseBracket z) := h
      _ ≤ C1 * Real.exp (-1 * ‖z‖) := by gcongr
  have hflowc : Continuous (fun p : (Set.Icc (0 : ℝ) τ) × Phase =>
      spFlow E 0 p.1.val p.2) := by
    simpa [Function.comp_def] using spJetH_continuous hflow_jet
  have htail : ∃ A : ℝ, ∀ (i : Set.Icc (0 : ℝ) τ) (y : Phase),
      expW 1 (spFlow E 0 i.val y) ≤ A * expW (1 / 6 : ℝ) y := by
    obtain ⟨A, hA⟩ := spExp_flow_expW_le (E := E) (M := M) (L := L) (τ := τ)
      hL0 hEc hLip hM hτ1 hMτ
    exact ⟨A, fun i y => hA i.val i.2 y⟩
  have hcomp := jet_comp (w := expW 1) (w' := expW (1 / 6 : ℝ))
    (slowW_expW (by norm_num : (0 : ℝ) ≤ 1)) (slowW_expW (by norm_num))
    (β := 0) le_rfl zero_le_one m hdatum hdatum0 (fun _ => hflow_jet) hflowc
    ⟨Lφ, fun i y y' => hLφ i.val i.2 y y'⟩ htail
  simpa [spExpTransDens, Function.comp_def] using hcomp

end RieszChaos.I1
