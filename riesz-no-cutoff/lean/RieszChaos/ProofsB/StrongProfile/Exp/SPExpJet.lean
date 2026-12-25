module

public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpWeights
public import RieszChaos.ProofsB.StrongProfile.Jet.FlowJet

/-!
# Conditional all-order Schwartz regularity for the non-Gaussian transport

If the given spatial field `E` has bounded continuous spatial derivatives of
every order (jets `JetH unitW 0 m`), then the transported non-Gaussian density
`spExpTransDens E` is uniformly Schwartz on `[0, τ]`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace ContDiff
open RepulsiveChaos.ExampleSplit

namespace RieszChaos.I1

open RieszChaos

/-! ## Jets of the non-Gaussian datum -/

lemma exp_neg_le_rpow_neg {q : ℝ} (hq : 0 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → Real.exp (-t) ≤ C * t ^ (-q) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, q ≤ (n : ℝ) := ⟨Nat.ceil q, Nat.le_ceil q⟩
  obtain ⟨C, hC0, hC⟩ := pow_mul_exp_neg_le n
  refine ⟨C, hC0, fun t ht => ?_⟩
  have ht1 : 0 < t := by linarith
  have h1 : t ^ n * Real.exp (-t) ≤ C := hC t (by linarith)
  have hpow : t ^ (n : ℝ) ≤ t ^ n := by
    rw [Real.rpow_natCast]
  have hqt : t ^ q ≤ t ^ n := by
    have hle : (n : ℝ) ≤ (n : ℝ) := le_rfl
    calc t ^ q ≤ t ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le ht hn
      _ = t ^ n := Real.rpow_natCast t n
  have hmul : Real.exp (-t) * t ^ q ≤ C := by
    have hle2 : Real.exp (-t) * t ^ q ≤ t ^ n * Real.exp (-t) := by
      have := mul_le_mul_of_nonneg_left hqt (Real.exp_pos (-t)).le
      rwa [mul_comm (Real.exp (-t)) (t ^ n)] at this
    exact hle2.trans h1
  have hnegq : 0 ≤ t ^ (-q) := Real.rpow_nonneg ht1.le _
  have h := mul_le_mul_of_nonneg_right hmul hnegq
  rw [mul_assoc, ← Real.rpow_add ht1, add_neg_cancel, Real.rpow_zero, mul_one] at h
  exact h

lemma spExpDatum_contDiff_nat (m : ℕ) : ContDiff ℝ (m : ℕ∞ω) spExpDatum := by
  have hraw : ContDiff ℝ (∞ : ℕ∞ω) spExpDatum := spExpDatum_contDiff
  exact hraw.of_le (by simp)

lemma spExpDatum_jet_weight (q : ℝ) (hq : 0 ≤ q) (m : ℕ) :
    JetH (spJBWeight q) 0 m ℝ (fun (_ : Unit) => spExpDatum) := by
  have hdec : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase,
      ‖iteratedFDeriv ℝ j spExpDatum z‖ ≤ C * spJBWeight q z := by
    intro j
    obtain ⟨C0, hC00, hC0⟩ := spExpDatum_iteratedFDeriv_bound j
    obtain ⟨Ce, hCe0, hCe⟩ := exp_neg_le_rpow_neg hq
    refine ⟨C0 * Ce, mul_nonneg hC00 hCe0, fun z => ?_⟩
    have hjb := one_le_japaneseBracket z
    have hexp := hCe (japaneseBracket z) hjb
    calc ‖iteratedFDeriv ℝ j spExpDatum z‖
        ≤ C0 * Real.exp (-japaneseBracket z) := hC0 z
      _ ≤ C0 * (Ce * japaneseBracket z ^ (-q)) :=
          mul_le_mul_of_nonneg_left hexp hC00
      _ = C0 * Ce * spJBWeight q z := by unfold spJBWeight; ring
  choose C hC0 hC using hdec
  let K : ℝ := ∑ j ∈ Finset.range (m + 1), C j
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun j _ => (hC0 j)
  have hbound : ∃ K : ℝ, ∀ j ≤ m, ∀ y : Phase,
      ‖iteratedFDeriv ℝ j spExpDatum y‖ ≤ K * spJBWeight q y := by
    refine ⟨K, fun j hj y => ?_⟩
    have hle : C j ≤ K := by
      refine Finset.single_le_sum (f := C) (fun i _ => hC0 i) ?_
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    exact ((hC j y).trans (mul_le_mul_of_nonneg_right hle (spJBWeight_nonneg q y)))
  exact jet_of_contDiff_zero (ι := Unit) (V := Phase) (W := ℝ)
    (spJBWeight_slow hq) m (spExpDatum_contDiff_nat m) hbound

lemma spExpDatum_bound_weight (q : ℝ) (hq : 0 ≤ q) :
    ∃ K : ℝ, ∀ y : Phase, ‖spExpDatum y‖ ≤ K * spJBWeight q y := by
  obtain ⟨C0, hC00, hC0⟩ := spExpDatum_iteratedFDeriv_bound 0
  obtain ⟨Ce, hCe0, hCe⟩ := exp_neg_le_rpow_neg hq
  refine ⟨C0 * Ce, fun y => ?_⟩
  have hjb := one_le_japaneseBracket y
  have hexp := hCe (japaneseBracket y) hjb
  have hC0' : ‖spExpDatum y‖ ≤ C0 * Real.exp (-japaneseBracket y) := by
    simpa [norm_iteratedFDeriv_zero] using hC0 y
  calc ‖spExpDatum y‖ ≤ C0 * Real.exp (-japaneseBracket y) := hC0'
    _ ≤ C0 * (Ce * japaneseBracket y ^ (-q)) := mul_le_mul_of_nonneg_left hexp hC00
    _ = C0 * Ce * spJBWeight q y := by unfold spJBWeight; ring

/-- Pointwise bound with Japanese-bracket weight for the transported
non-Gaussian density. -/
lemma spExpDatum_pow_exp_third (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase,
      japaneseBracket z ^ k * Real.exp (-(1 / 3 : ℝ) * japaneseBracket z) ≤ C := by
  obtain ⟨C, hC0, hC⟩ := pow_mul_exp_neg_le k
  refine ⟨(3 : ℝ) ^ k * C, by positivity, fun z => ?_⟩
  have hjbn : 0 ≤ japaneseBracket z := (japaneseBracket_pos z).le
  have h := hC (japaneseBracket z / 3) (by positivity)
  have hdiv : (japaneseBracket z / 3) ^ k = japaneseBracket z ^ k / 3 ^ k := by
    rw [div_pow]
  have hexp : Real.exp (-(japaneseBracket z / 3)) = Real.exp (-(1 / 3 : ℝ) * japaneseBracket z) := by
    congr 1; ring
  rw [hdiv, hexp] at h
  have h3 : (0 : ℝ) < 3 ^ k := by positivity
  calc japaneseBracket z ^ k * Real.exp (-(1 / 3 : ℝ) * japaneseBracket z)
      = 3 ^ k * (japaneseBracket z ^ k / 3 ^ k * Real.exp (-(1 / 3 : ℝ) * japaneseBracket z)) := by
        field_simp
    _ ≤ 3 ^ k * C := by gcongr

/-- **Conditional all-order Schwartz regularity** for the non-Gaussian
transported density: if `E` has bounded continuous spatial derivatives of
every order on all of `ℝ × Pos`, then `spExpTransDens E` is uniformly
Schwartz on `[0, τ]`. -/
theorem spExpTransDens_uniformSchwartz_of_jet {E : ℝ → Pos → Pos} {M L τ : ℝ}
    (hL0 : 0 ≤ L)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 4) (hMτ : M * τ ≤ 1 / 32)
    (hEjet : ∀ m : ℕ, 1 ≤ m →
      JetH unitW 0 m Pos (fun t : ℝ => fun x : Pos => E t x)) :
    UniformSchwartz (τ - 1) (spExpTransDens E) := by
  have hIcc : profileTimeInterval (τ - 1) = Set.Icc 0 τ := by
    unfold profileTimeInterval
    congr 2
    ring
  have hφ : CoulombCutoff.IsTimeDepFlow (spVF E) (spFlow E) :=
    spFlow_isFlow (spFlow_exists hL0 hEc hLip)
  obtain ⟨Lφ, hLφ0, hLφ⟩ := sp_flow_lipschitz_initial (E := E) (L := L) (τ := τ)
    hL0 hEc hLip hτ0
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
  have htrans_jet : ∀ (m : ℕ) (hm : 1 ≤ m) (q : ℝ) (hq : 0 ≤ q),
      JetH (spJBWeight q) 0 m ℝ (fun t : Set.Icc (0 : ℝ) τ => fun z : Phase =>
        spExpTransDens E t.val z) := by
    intro m hm q hq
    have hflow := hflow_jet m hm
    have hdatum : JetH (spJBWeight q) 0 m ℝ (fun (_ : Unit) => spExpDatum) :=
      spExpDatum_jet_weight q hq m
    have hdatum0 := spExpDatum_bound_weight q hq
    have hflowc : Continuous (fun p : (Set.Icc (0 : ℝ) τ) × Phase =>
        spFlow E 0 p.1.val p.2) := by
      simpa [Function.comp_def] using spJetH_continuous hflow
    have htail : ∃ A : ℝ, ∀ (i : Set.Icc (0 : ℝ) τ) (y : Phase),
        spJBWeight q (spFlow E 0 i.val y) ≤ A * spJBWeight q y := by
      obtain ⟨A, hA0, hA⟩ := spExp_flow_jb_weight_le (E := E) (M := M) (L := L) (τ := τ)
        hL0 hEc hLip hM hτ1 hMτ hq
      refine ⟨A, fun i y => ?_⟩
      exact hA i.val i.2 y
    have hcomp := jet_comp (ι := Set.Icc (0 : ℝ) τ) (V := Phase) (V' := Phase) (W := ℝ)
      (spJBWeight_slow hq) (spJBWeight_slow hq) (β := 0) le_rfl zero_le_one m
      hdatum hdatum0 (fun _ => hflow) hflowc
      ⟨Lφ, fun i y y' => hLφ i.val i.2 y y'⟩ htail
    simpa [spExpTransDens, Function.comp_def] using hcomp
  refine ⟨?_, ?_⟩
  · intro t ht
    rw [hIcc] at ht
    rw [contDiff_infty]
    intro n
    have hjet := htrans_jet (n + 1) (Nat.succ_pos n) 0 le_rfl
    have hcd := (jet_to_contDiff (m := n + 1) hjet).1
    have hcdt := hcd ⟨t, ht⟩
    have hcdt' : ContDiff ℝ ((n + 1 : ℕ) : ℕ∞ω) (spExpTransDens E t) := by
      simpa using hcdt
    change ContDiff ℝ (n : ℕ∞ω) (spExpTransDens E t)
    exact hcdt'.of_le (by simp)
  · intro n k
    cases n with
    | zero =>
      obtain ⟨Ck, hCk0, hCk⟩ := spExpDatum_pow_exp_third k
      let Cg : ℝ := (∫ w : Phase, spExpRaw w)⁻¹
      have hCg0 : 0 ≤ Cg := (inv_pos.mpr spExpRaw_integral_pos).le
      refine ⟨Cg * Ck, mul_nonneg hCg0 hCk0, fun t ht z => ?_⟩
      rw [hIcc] at ht
      have hpt := spExp_transDens_point_bound (E := E) (M := M) (L := L) (τ := τ)
        hL0 hEc hLip hM hτ1 hMτ ht.1 ht.2 z
      have hnorm : ‖iteratedFDeriv ℝ 0 (spExpTransDens E t) z‖ =
          ‖spExpTransDens E t z‖ := by
        rw [norm_iteratedFDeriv_zero]
      rw [hnorm]
      have hpos : 0 < spExpTransDens E t z := by
        unfold spExpTransDens spExpDatum
        exact mul_pos (inv_pos.mpr spExpRaw_integral_pos) (spExpRaw_pos _)
      have hpt_norm : ‖spExpTransDens E t z‖ ≤
          Cg * Real.exp (-(1 / 3 : ℝ) * japaneseBracket z) := by
        rw [Real.norm_of_nonneg hpos.le]
        simpa [Cg] using hpt
      have hjbk0 : 0 ≤ japaneseBracket z ^ k := pow_nonneg (japaneseBracket_pos z).le k
      calc japaneseBracket z ^ k * ‖spExpTransDens E t z‖
          ≤ japaneseBracket z ^ k *
              (Cg * Real.exp (-(1 / 3 : ℝ) * japaneseBracket z)) :=
            mul_le_mul_of_nonneg_left hpt_norm hjbk0
        _ = Cg * (japaneseBracket z ^ k *
              Real.exp (-(1 / 3 : ℝ) * japaneseBracket z)) := by ring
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
      have hbd' : ‖iteratedFDeriv ℝ (n + 1) (spExpTransDens E t) z‖ ≤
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
      have hbd'' : ‖iteratedFDeriv ℝ (n + 1) (spExpTransDens E t) z‖ ≤
          max K 0 * japaneseBracket z ^ (-q) :=
        hbd'.trans (mul_le_mul_of_nonneg_right (le_max_left K 0) hjbq0)
      calc japaneseBracket z ^ k * ‖iteratedFDeriv ℝ (n + 1) (spExpTransDens E t) z‖
          ≤ japaneseBracket z ^ k * (max K 0 * japaneseBracket z ^ (-q)) :=
            mul_le_mul_of_nonneg_left hbd'' hfactor0
        _ = max K 0 * (japaneseBracket z ^ k * japaneseBracket z ^ (-q)) := by ring
        _ ≤ max K 0 * 1 := by
            apply mul_le_mul_of_nonneg_left hprod (le_max_right K 0)
        _ = max K 0 := mul_one _

end RieszChaos.I1
