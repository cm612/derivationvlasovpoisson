module

public import RieszChaos.ProofsB.StrongProfile.Short.SPJetSchwartzCore
public import RieszChaos.ProofsB.StrongProfile.Short.SPFirstOrder
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Bornology.Constructions

/-!
# Conditional all-order Schwartz regularity via jet flows

The jet calculus of `RepulsiveChaos.Final.Example.FlowJet` (Part D, used with
reference) gives all-order phase regularity of the characteristic flow once
the spatial field `E` has bounded derivatives of all orders.  Composing the
flow jet with the Gaussian datum, whose derivatives decay faster than any
polynomial (see `SPDatumDecay.lean`), yields the short-interval
`UniformSchwartz` property of `spTransDens E`.

The only analytic input left open is that the fixed field `E` itself has
bounded derivatives of all orders (`hEjet` below): this is the convolution
bootstrap `E = K_α * ρ` from regularity of the transported density.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace ContDiff
open RepulsiveChaos.ExampleSplit

namespace RieszChaos.I1

open RieszChaos
/-- `spDatum` as a weighted jet: its derivatives decay like `⟨z⟩^{-q}`. -/
lemma spDatum_jet_weight (q : ℝ) (hq : 0 ≤ q) (m : ℕ) :
    JetH (spJBWeight q) 0 m ℝ (fun (_ : Unit) => spDatum) := by
  have hdec : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase,
      ‖iteratedFDeriv ℝ j spDatum z‖ ≤ C * spJBWeight q z := fun j =>
    spDatum_iteratedFDeriv_decay j q hq
  choose C hC using hdec
  let K : ℝ := ∑ j ∈ Finset.range (m + 1), C j
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun j hj => (hC j).1
  have hbound : ∃ K : ℝ, ∀ j ≤ m, ∀ y : Phase,
      ‖iteratedFDeriv ℝ j spDatum y‖ ≤ K * spJBWeight q y := by
    refine ⟨K, fun j hj y => ?_⟩
    have hle : C j ≤ K := by
      refine Finset.single_le_sum (f := C) (fun i hi => (hC i).1) ?_
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    exact ((hC j).2 y).trans
      (mul_le_mul_of_nonneg_right hle (spJBWeight_nonneg q y))
  exact jet_of_contDiff_zero (ι := Unit) (V := Phase) (W := ℝ)
    (spJBWeight_slow hq) m (spDatum_contDiff_nat m) hbound

lemma spJetH_continuous {ι V W : Type} [TopologicalSpace ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {w : V → ℝ} {β : ℝ} {m : ℕ} {g : ι → V → W} (hg : JetH w β m W g) :
    Continuous (fun p : ι × V => g p.1 p.2) := by
  cases m with
  | zero => exact hg.1
  | succ m => exact hg.1

/-- **Conditional all-order Schwartz regularity.**  If the given spatial field
`E` has bounded continuous derivatives of every order in `x` (uniformly in
`t ∈ ℝ`, packaged as jets `JetH unitW 0 m Pos`), then the transported
Gaussian `spTransDens E` is uniformly Schwartz on `[0, τ]`. -/
theorem spTransDens_uniformSchwartz_of_jet {E : ℝ → Pos → Pos} {M L τ : ℝ}
    (hL0 : 0 ≤ L)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 4) (hMτ : M * τ ≤ 1 / 32)
    (hEjet : ∀ m : ℕ, 1 ≤ m →
      JetH unitW 0 m Pos (fun t : ℝ => fun x : Pos => E t x)) :
    UniformSchwartz (τ - 1) (spTransDens E) := by
  have hIcc : profileTimeInterval (τ - 1) = Set.Icc 0 τ := by
    unfold profileTimeInterval
    congr 2
    ring
  have hφ : CoulombCutoff.IsTimeDepFlow (spVF E) (spFlow E) :=
    spFlow_isFlow (spFlow_exists hL0 hEc hLip)
  obtain ⟨Lφ, hLφ0, hLφ⟩ := sp_flow_lipschitz_initial (E := E) (L := L) (τ := τ)
    hL0 hEc hLip hτ0
  -- weighted flow jets on `[0, τ]`
  have hflow_jet : ∀ (m : ℕ) (hm : 1 ≤ m),
      JetH unitW 0 m Phase (fun t : Set.Icc (0 : ℝ) τ => fun z : Phase =>
        spFlow E 0 t.val z) := by
    intro m hm
    let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) τ ×ˢ Set.Icc (0 : ℝ) τ
    have hS : Bornology.IsBounded S :=
      (Metric.isBounded_Icc (0 : ℝ) τ).prod (Metric.isBounded_Icc (0 : ℝ) τ)
    have hFjet : JetH unitW 0 m Phase (fun t : ℝ => fun z : Phase => spVF E t z) :=
      spVF_jet hm (hEjet m hm)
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
  -- composition with the Gaussian datum
  have htrans_jet : ∀ (m : ℕ) (hm : 1 ≤ m) (q : ℝ) (hq : 0 ≤ q),
      JetH (spJBWeight q) 0 m ℝ (fun t : Set.Icc (0 : ℝ) τ => fun z : Phase =>
        spTransDens E t.val z) := by
    intro m hm q hq
    have hflow := hflow_jet m hm
    have hdatum : JetH (spJBWeight q) 0 m ℝ (fun (_ : Unit) => spDatum) :=
      spDatum_jet_weight q hq m
    have hdatum0 : ∃ K : ℝ, ∀ y : Phase, ‖spDatum y‖ ≤ K * spJBWeight q y := by
      obtain ⟨C, hC0, hCbd⟩ := spDatum_iteratedFDeriv_decay 0 q hq
      refine ⟨C, fun y => ?_⟩
      simpa [spJBWeight, norm_iteratedFDeriv_zero] using hCbd y
    have hflowc : Continuous (fun p : (Set.Icc (0 : ℝ) τ) × Phase =>
        spFlow E 0 p.1.val p.2) := by
      simpa [Function.comp_def] using spJetH_continuous hflow
    have htail : ∃ A : ℝ, ∀ (i : Set.Icc (0 : ℝ) τ) (y : Phase),
        spJBWeight q (spFlow E 0 i.val y) ≤ A * spJBWeight q y := by
      obtain ⟨A, hA0, hA⟩ := sp_flow_jb_weight_le (E := E) (M := M) (L := L) (τ := τ)
        hL0 hEc hLip hM hτ1 hMτ hq
      refine ⟨A, fun i y => ?_⟩
      exact hA i.val i.2 y
    have hcomp := jet_comp (ι := Set.Icc (0 : ℝ) τ) (V := Phase) (V' := Phase) (W := ℝ)
      (spJBWeight_slow hq) (spJBWeight_slow hq) (β := 0) le_rfl zero_le_one m
      hdatum hdatum0 (fun _ => hflow) hflowc
      ⟨Lφ, fun i y y' => hLφ i.val i.2 y y'⟩ htail
    simpa [spTransDens, Function.comp_def] using hcomp
  refine ⟨?_, ?_⟩
  · intro t ht
    rw [hIcc] at ht
    rw [contDiff_infty]
    intro n
    have hjet := htrans_jet (n + 1) (Nat.succ_pos n) 0 le_rfl
    have hcd := (jet_to_contDiff (m := n + 1) hjet).1
    have hcdt := hcd ⟨t, ht⟩
    have hcdt' : ContDiff ℝ ((n + 1 : ℕ) : ℕ∞ω) (spTransDens E t) := by
      simpa using hcdt
    change ContDiff ℝ (n : ℕ∞ω) (spTransDens E t)
    exact hcdt'.of_le (by simp)
  · intro n k
    cases n with
    | zero =>
      obtain ⟨Ck, hCk0, hCk⟩ := japaneseBracket_pow_mul_exp_le k (c := 1 / 8) (by norm_num)
      let Cg : ℝ := (Real.pi ^ (3 : ℝ))⁻¹ * Real.exp (1 / 4)
      have hCg0 : 0 ≤ Cg := by
        have hpi : 0 ≤ Real.pi ^ (3 : ℝ) := (Real.rpow_pos_of_pos Real.pi_pos 3).le
        simp only [Cg]
        positivity
      refine ⟨Cg * Ck, mul_nonneg hCg0 hCk0, fun t ht z => ?_⟩
      rw [hIcc] at ht
      have hpt := spTransDens_point_bound (E := E) (M := M) (L := L) (τ := τ)
        hL0 hEc hLip hM hτ1 hMτ ht.1 ht.2 z
      have hnorm : ‖iteratedFDeriv ℝ 0 (spTransDens E t) z‖ = ‖spTransDens E t z‖ := by
        rw [norm_iteratedFDeriv_zero]
      rw [hnorm]
      have hjbk0 : 0 ≤ japaneseBracket z ^ k :=
        pow_nonneg (japaneseBracket_pos z).le k
      have hpt' : ‖spTransDens E t z‖ ≤
          Cg * Real.exp (-(1 / 8 : ℝ) * phaseNormSq z) := by
        simpa [Cg] using hpt
      calc japaneseBracket z ^ k * ‖spTransDens E t z‖
          ≤ japaneseBracket z ^ k *
              (Cg * Real.exp (-(1 / 8 : ℝ) * phaseNormSq z)) :=
            mul_le_mul_of_nonneg_left hpt' hjbk0
        _ = Cg * (japaneseBracket z ^ k * Real.exp (-(1 / 8 : ℝ) * phaseNormSq z)) := by
            ring
        _ ≤ Cg * Ck := mul_le_mul_of_nonneg_left (hCk z) hCg0
    | succ n =>
      let q : ℝ := (k : ℝ) + 1
      have hq : 0 ≤ q := by dsimp [q]; positivity
      have hjet := htrans_jet (n + 1) (Nat.succ_pos n) q hq
      obtain ⟨-, hK, -, -⟩ := jet_to_contDiff (m := n + 1) hjet
      obtain ⟨K, hKbd⟩ := hK
      refine ⟨max K 0, le_max_right _ _, fun t ht z => ?_⟩
      rw [hIcc] at ht
      have hbd := hKbd ⟨t, ht⟩ z (n + 1) (by omega) le_rfl
      have hbd' : ‖iteratedFDeriv ℝ (n + 1) (spTransDens E t) z‖ ≤
          K * japaneseBracket z ^ (-q) := by
        simpa [spJBWeight] using hbd
      have hjbpos : 0 < japaneseBracket z := japaneseBracket_pos z
      have hprod : japaneseBracket z ^ k * japaneseBracket z ^ (-q) ≤ 1 := by
        have hk : japaneseBracket z ^ k = japaneseBracket z ^ (k : ℝ) :=
          (Real.rpow_natCast _ k).symm
        rw [hk, ← Real.rpow_add hjbpos]
        have hexp : (k : ℝ) + -q = -1 := by dsimp [q]; ring
        rw [hexp]
        exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_japaneseBracket z) (by norm_num)
      have hfactor0 : 0 ≤ japaneseBracket z ^ k := pow_nonneg hjbpos.le k
      have hjbq0 : 0 ≤ japaneseBracket z ^ (-q) := Real.rpow_nonneg hjbpos.le _
      have hbd'' : ‖iteratedFDeriv ℝ (n + 1) (spTransDens E t) z‖ ≤
          max K 0 * japaneseBracket z ^ (-q) :=
        hbd'.trans (mul_le_mul_of_nonneg_right (le_max_left K 0) hjbq0)
      calc japaneseBracket z ^ k * ‖iteratedFDeriv ℝ (n + 1) (spTransDens E t) z‖
          ≤ japaneseBracket z ^ k * (max K 0 * japaneseBracket z ^ (-q)) :=
            mul_le_mul_of_nonneg_left hbd'' hfactor0
        _ = max K 0 * (japaneseBracket z ^ k * japaneseBracket z ^ (-q)) := by ring
        _ ≤ max K 0 * 1 := by
            apply mul_le_mul_of_nonneg_left hprod (le_max_right K 0)
        _ = max K 0 := mul_one _
        _ ≤ max K 0 := le_rfl

end RieszChaos.I1
