module

public import VPFPChaos.Tracking.X2.DCompValid

/-!
# X2: component-size tail bound and moment bound

Using the leaf integral for the close-pair indicator and the finite cardinal estimate
for parent codes, this file proves the geometric tail bound for the size of the
component of a fixed particle and then its `r`-th moment bound.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open CoulombCutoff MeasureTheory ProbabilityTheory Set Classical
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- The leaf constant for the close-pair indicator: `C₀ (∫e^{-κ|v|²}) (4π/3) c³`. -/
noncomputable def trkX2_edgeLeafConst (C0 κ c : ℝ) : ℝ :=
  C0 * trkX2_velInt κ * (4 * Real.pi / 3) * c ^ 3

/-- The close-pair leaf constant is nonnegative. -/
lemma trkX2_edgeLeafConst_nonneg {C0 κ c : ℝ} (hC0 : 0 ≤ C0) (hc : 0 ≤ c) :
    0 ≤ trkX2_edgeLeafConst C0 κ c := by
  unfold trkX2_edgeLeafConst
  have hv := trkX2_velInt_nonneg κ
  positivity

/-- The measurable event that all edges of a parent code are close. -/
noncomputable def trkX2_codeEvent {N : ℕ} (c : ℝ) (i : Fin N) (j : ℕ)
    (S : Finset (Fin N)) (hcard : S.card = j) (q : Fin j → Fin j) :
    Set (Fin N → Pos) :=
  {X | ∀ k : Fin j, trkX2_subsetVertex hcard k ≠ i →
    trkX2_dist X (trkX2_subsetVertex hcard k)
      (trkX2_subsetVertex hcard (q k)) ≤ trkX2_R c N}

/-- The close-edge event for a parent code is measurable. -/
lemma trkX2_measurable_codeEvent {N : ℕ} (c : ℝ) (i : Fin N) (j : ℕ)
    (S : Finset (Fin N)) (hcard : S.card = j) (q : Fin j → Fin j) :
    MeasurableSet (trkX2_codeEvent c i j S hcard q) := by
  classical
  unfold trkX2_codeEvent
  rw [show {X : Fin N → Pos | ∀ k : Fin j,
        trkX2_subsetVertex hcard k ≠ i →
          trkX2_dist X (trkX2_subsetVertex hcard k)
            (trkX2_subsetVertex hcard (q k)) ≤ trkX2_R c N}
      = ⋂ k : Fin j, {X : Fin N → Pos | trkX2_subsetVertex hcard k ≠ i →
          trkX2_dist X (trkX2_subsetVertex hcard k)
            (trkX2_subsetVertex hcard (q k)) ≤ trkX2_R c N} from by
    ext X; simp]
  refine MeasurableSet.iInter (fun k : Fin j => ?_)
  by_cases hk : trkX2_subsetVertex hcard k = i
  · have hset : {X : Fin N → Pos | trkX2_subsetVertex hcard k ≠ i →
        trkX2_dist X (trkX2_subsetVertex hcard k)
          (trkX2_subsetVertex hcard (q k)) ≤ trkX2_R c N} = Set.univ := by
      ext X
      simp [hk]
    rw [hset]
    exact MeasurableSet.univ
  · have hset : {X : Fin N → Pos | trkX2_subsetVertex hcard k ≠ i →
        trkX2_dist X (trkX2_subsetVertex hcard k)
          (trkX2_subsetVertex hcard (q k)) ≤ trkX2_R c N}
        = {X : Fin N → Pos | trkX2_dist X (trkX2_subsetVertex hcard k)
            (trkX2_subsetVertex hcard (q k)) ≤ trkX2_R c N} := by
      ext X
      simp [hk]
    rw [hset]
    have hdist : Measurable fun X : Fin N → Pos =>
        trkX2_dist X (trkX2_subsetVertex hcard k)
          (trkX2_subsetVertex hcard (q k)) := by
      unfold trkX2_dist
      have ha : Measurable fun X : Fin N → Pos => X (trkX2_subsetVertex hcard k) :=
        measurable_pi_apply _
      have hb : Measurable fun X : Fin N → Pos => X (trkX2_subsetVertex hcard (q k)) :=
        measurable_pi_apply _
      exact (ha.sub hb).norm
    exact measurableSet_le hdist measurable_const

/-- **Measure of one valid parent-code event** is at most `β^(j-1)`. -/
lemma trkX2_codeEvent_measure_le {fIn : Phase → ℝ} {C0 m κ c : ℝ} {N : ℕ}
    (hc : 0 < c) (hN : 2 ≤ N) {j : ℕ} (hj : 2 ≤ j) (i : Fin N)
    (hmass : ∫⁻ z : Phase, ENNReal.ofReal (fIn z) = 1)
    (hfm : Measurable fIn) (hnn : ∀ z : Phase, 0 ≤ fIn z)
    (hC0 : 0 < C0) (hm : 3 < m) (hκ : 0 < κ)
    (hbound : ∀ z : Phase,
      fIn z ≤ C0 * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖z.2‖ ^ 2)))
    (S : Finset (Fin N)) (hcard : S.card = j) (q : Fin j → Fin j)
    (hvalid : trkX2_ValidParent S i j hcard q) :
    (Measure.pi fun _ : Fin N => marginalX (initialMeasure fIn))
        (trkX2_codeEvent c i j S hcard q)
      ≤ (ENNReal.ofReal (trkX2_edgeLeafConst C0 κ c * (N : ℝ)⁻¹)) ^ (j - 1) := by
  classical
  let ν : Measure Pos := marginalX (initialMeasure fIn)
  haveI hμprob : IsProbabilityMeasure (initialMeasure fIn) :=
    trkX2_initialMeasure_isProb fIn hmass
  haveI hνprob : IsProbabilityMeasure ν := by
    change IsProbabilityMeasure (marginalX (initialMeasure fIn))
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 hμprob
  obtain ⟨ord⟩ := hvalid
  let l : Fin (j - 1) → Fin N := fun t =>
    trkX2_subsetVertex hcard (ord.σ t).val
  let p : Fin (j - 1) → Fin N := fun t =>
    trkX2_subsetVertex hcard (q (ord.σ t).val)
  have hl : Function.Injective l := ord.l_injective
  have hp : ∀ t s : Fin (j - 1), s ≤ t → p t ≠ l s :=
    ord.p_parent_ok
  have hleaf : ∀ y : Pos, ∫⁻ x : Pos, trkX2_eind c N x y ∂ν
      ≤ ENNReal.ofReal (trkX2_edgeLeafConst C0 κ c * (N : ℝ)⁻¹) := by
    intro y
    refine (trkX2_eind_leaf_le (fIn := fIn) (C0 := C0) (m := m) (κ := κ) (c := c)
      (N := N) hc hN hfm hnn hC0 hm hκ hbound y).trans (le_of_eq ?_)
    rfl
  have hforest := trkX2_eind_forest_integral_le (ν := ν) (c := c) (N := N)
    (β := ENNReal.ofReal (trkX2_edgeLeafConst C0 κ c * (N : ℝ)⁻¹))
    hleaf (j - 1) l p hl hp
  have hprod_eq : ∀ X : Fin N → Pos,
      ∏ t : Fin (j - 1), trkX2_eind c N (X (l t)) (X (p t))
        = (trkX2_codeEvent c i j S hcard q).indicator (fun _ => (1 : ℝ≥0∞)) X := by
    intro X
    by_cases hX : X ∈ trkX2_codeEvent c i j S hcard q
    · rw [Set.indicator_of_mem hX]
      apply Finset.prod_eq_one
      intro t _
      have hne : trkX2_subsetVertex hcard (ord.σ t).val ≠ i := by
        intro hEq
        have hv : (ord.σ t).val = ord.r0 := by
          apply (S.orderEmbOfFin hcard).injective
          rw [ord.r0_eq]
          simpa [trkX2_subsetVertex] using hEq
        exact (ord.σ t).2 hv
      have hdist : trkX2_dist X (l t) (p t) ≤ trkX2_R c N := by
        exact hX (ord.σ t).val hne
      unfold trkX2_eind
      have hdist' : ‖X (l t) - X (p t)‖ ≤ trkX2_R c N := by
        simpa [trkX2_dist, l, p] using hdist
      rw [ite_eq_left hdist']
    · rw [Set.indicator_of_notMem hX]
      have hnot : ∃ k : Fin j,
          trkX2_subsetVertex hcard k ≠ i ∧
            ¬ trkX2_dist X (trkX2_subsetVertex hcard k)
                (trkX2_subsetVertex hcard (q k)) ≤ trkX2_R c N := by
        by_contra h
        apply hX
        intro k hk
        by_contra hd
        exact h ⟨k, hk, hd⟩
      obtain ⟨k, hkne, hkd⟩ := hnot
      have hk_r0 : k ≠ ord.r0 := by
        intro hk
        apply hkne
        rw [hk]
        simpa [trkX2_subsetVertex] using ord.r0_eq
      obtain ⟨t, ht⟩ := ord.σ_bij.2 ⟨k, hk_r0⟩
      have htval : (ord.σ t).val = k := congrArg Subtype.val ht
      have hdist_not : ¬ ‖X (l t) - X (p t)‖ ≤ trkX2_R c N := by
        have h := hkd
        simpa [trkX2_dist, l, p, htval] using h
      have hzero : trkX2_eind c N (X (l t)) (X (p t)) = 0 := by
        unfold trkX2_eind
        rw [ite_eq_right hdist_not]
      exact Finset.prod_eq_zero (Finset.mem_univ t) hzero
  have hmeasE := trkX2_measurable_codeEvent c i j S hcard q
  have hνE : (Measure.pi fun _ : Fin N => ν) (trkX2_codeEvent c i j S hcard q)
      = ∫⁻ X : Fin N → Pos,
          ∏ t : Fin (j - 1), trkX2_eind c N (X (l t)) (X (p t))
          ∂(Measure.pi fun _ : Fin N => ν) := by
    have hfun : (fun X : Fin N → Pos =>
        ∏ t : Fin (j - 1), trkX2_eind c N (X (l t)) (X (p t)))
        = (trkX2_codeEvent c i j S hcard q).indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext X
      exact hprod_eq X
    rw [hfun, lintegral_indicator hmeasE]
    simp [ν]
  calc (Measure.pi fun _ : Fin N => ν) (trkX2_codeEvent c i j S hcard q)
      = ∫⁻ X : Fin N → Pos,
          ∏ t : Fin (j - 1), trkX2_eind c N (X (l t)) (X (p t))
          ∂(Measure.pi fun _ : Fin N => ν) := hνE
    _ ≤ ENNReal.ofReal (trkX2_edgeLeafConst C0 κ c * (N : ℝ)⁻¹) ^ (j - 1) := hforest


/-- Convert the grown tree on `Fin ((j-1)+1)` to a valid parent code on `Fin j`. -/
lemma trkX2_growth_exists_fin {N j : ℕ} (hj : 2 ≤ j) {R : ℝ}
    (X : Fin N → Pos) (i : Fin N)
    (hcomp : j ≤ (trkX2_component R X i).card) :
    ∃ (S : Finset (Fin N)) (hi : i ∈ S) (hScard : S.card = j) (q : Fin j → Fin j),
      trkX2_ValidParent S i j hScard q ∧
        ∀ k : Fin j, trkX2_subsetVertex hScard k ≠ i →
          trkX2_dist X (trkX2_subsetVertex hScard k)
            (trkX2_subsetVertex hScard (q k)) ≤ R := by
  classical
  have hm : (j - 1) + 1 ≤ (trkX2_component R X i).card := by omega
  obtain ⟨v0, q0, hv00, hv0inj, hq0lt, hq0edge, hv0mem⟩ :=
    trkX2_partialTree_exists R X i (j - 1) hm
  let castE : Fin j → Fin ((j - 1) + 1) := Fin.cast (by omega : j = (j - 1) + 1)
  let v : Fin j → Fin N := fun k => v0 (castE k)
  let qvec : Fin (j - 1) → Fin j := fun t =>
    Fin.cast (by omega : (j - 1) + 1 = j) (q0 t)
  have hv0 : v ⟨0, by omega⟩ = i := by
    have hcast0 : castE ⟨0, by omega⟩ = (⟨0, by omega⟩ : Fin ((j - 1) + 1)) := by
      ext; simp [castE]
    simp only [v, hcast0]
    simpa using hv00
  have hvinj : Function.Injective v := by
    intro a b h
    have h' : castE a = castE b := hv0inj h
    ext
    simpa [castE, Fin.cast] using congrArg Fin.val h'
  have hqvec_val : ∀ t : Fin (j - 1), (qvec t).val = (q0 t).val := by
    intro t; simp [qvec]
  have hqlt : ∀ t : Fin (j - 1), (qvec t).val < t.val + 1 := by
    intro t
    rw [hqvec_val]
    exact hq0lt t
  have hqedge : ∀ t : Fin (j - 1),
      trkX2_edge R X (v ⟨t.val + 1, by omega⟩) (v (qvec t)) := by
    intro t
    have hchild : castE ⟨t.val + 1, by omega⟩ = t.succ := by
      ext; simp [castE, Fin.cast]
    have hpar : castE (qvec t) = q0 t := by
      ext
      simp [castE, qvec, Fin.cast]
    simpa [v, hchild, hpar] using hq0edge t
  let S : Finset (Fin N) := Finset.univ.image v
  have hiS : i ∈ S := by
    rw [Finset.mem_image]
    exact ⟨⟨0, by omega⟩, Finset.mem_univ _, hv0⟩
  have hScard : S.card = j := by
    rw [Finset.card_image_of_injective _ hvinj]
    simp
  have hvmem : ∀ k, v k ∈ S := fun k =>
    Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩
  have hsurj : ∀ x ∈ S, ∃ k, v k = x := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, -, hk⟩
    exact ⟨k, hk⟩
  obtain ⟨q, hvalid, hdist⟩ := trkX2_growth_to_valid_code hj X i hScard v hvmem hv0
    hvinj hsurj qvec hqlt hqedge
  exact ⟨S, hiS, hScard, q, hvalid, hdist⟩


/-- **Geometric tail bound for the component of a fixed particle.** -/
theorem trkX2_component_card_tail_le {fIn : Phase → ℝ} {C0 m κ c : ℝ}
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    (hmass : ∫⁻ z : Phase, ENNReal.ofReal (fIn z) = 1)
    (hfm : Measurable fIn) (hnn : ∀ z : Phase, 0 ≤ fIn z)
    (hC0 : 0 < C0) (hm : 3 < m) (hκ : 0 < κ)
    (hbound : ∀ z : Phase,
      fIn z ≤ C0 * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖z.2‖ ^ 2)))
    {N : ℕ} (hN : 2 ≤ N) {j : ℕ} (hj : 2 ≤ j) (hc : 0 < c) (i : Fin N) :
    (sampleLaw N fIn W)
        {ω : Config N × Noise N |
          j ≤ (trkX2_component (trkX2_R c N) (trkX2_initX ω) i).card}
      ≤ ENNReal.ofReal ((j : ℝ) * (2 * Real.exp 1 *
          trkX2_edgeLeafConst C0 κ c) ^ (j - 1)) := by
  classical
  haveI hWprob : IsProbabilityMeasure W := hW.isProbabilityMeasure
  haveI hμprob : IsProbabilityMeasure (initialMeasure fIn) :=
    trkX2_initialMeasure_isProb fIn hmass
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  let ST := {S : Finset (Fin N) // i ∈ S ∧ S.card = j}
  let QT : ST → Type := fun S =>
    {q : Fin j → Fin j // trkX2_ValidParent S.1 i j S.2.2 q}
  let α := Sigma QT
  let E : α → Set (Fin N → Pos) := fun a =>
    trkX2_codeEvent c i j a.1.1 a.1.2.2 a.2.1
  let U : Set (Fin N → Pos) := ⋃ a : α, E a
  have hEmeas : ∀ a : α, MeasurableSet (E a) := fun a =>
    trkX2_measurable_codeEvent c i j a.1.1 a.1.2.2 a.2.1
  have hUmeas : MeasurableSet U := MeasurableSet.iUnion hEmeas
  have hsub : {ω : Config N × Noise N |
        j ≤ (trkX2_component (trkX2_R c N) (trkX2_initX ω) i).card}
      ⊆ {ω : Config N × Noise N | trkX2_initX ω ∈ U} := by
    intro ω hω
    obtain ⟨S, hiS, hScard, q, hvalid, hdist⟩ :=
      trkX2_growth_exists_fin hj (trkX2_initX ω) i hω
    let a : α := ⟨⟨S, hiS, hScard⟩, ⟨q, hvalid⟩⟩
    exact Set.mem_iUnion.2 ⟨a, by
      intro k hk
      exact hdist k hk⟩
  -- bound the cardinality of the parent-code index type
  have hcard_alpha : (Fintype.card α : ℝ)
      ≤ (N : ℝ) ^ (j - 1) / ((j - 1).factorial : ℝ) * (j : ℝ) ^ j := by
    have h1 : Fintype.card α ≤ Fintype.card ST * j ^ j := by
      rw [Fintype.card_sigma]
      calc ∑ S : ST, Fintype.card (QT S)
          ≤ ∑ _S : ST, j ^ j := by
            apply Finset.sum_le_sum
            intro S _
            have hinj : Function.Injective fun q : QT S => q.1 :=
              fun a b h => Subtype.ext h
            calc Fintype.card (QT S) ≤ Fintype.card (Fin j → Fin j) :=
                  Fintype.card_le_of_injective _ hinj
              _ = j ^ j := trkX2_card_parent_functions j
        _ = Fintype.card ST * j ^ j := by
            simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h1R : (Fintype.card α : ℝ) ≤ (Fintype.card ST : ℝ) * (j : ℝ) ^ j := by
      exact_mod_cast h1
    have hSTbound : (Fintype.card ST : ℝ)
        ≤ (N : ℝ) ^ (j - 1) / ((j - 1).factorial : ℝ) :=
      trkX2_card_subsets_with_root_le (N := N) (j := j) i
    exact h1R.trans (mul_le_mul_of_nonneg_right hSTbound (by positivity))
  -- β and the ENNReal-to-real conversion
  set K : ℝ := trkX2_edgeLeafConst C0 κ c with hKdef
  have hKnn : 0 ≤ K := by
    rw [hKdef]
    exact trkX2_edgeLeafConst_nonneg hC0.le hc.le
  set β : ℝ≥0∞ := ENNReal.ofReal (K * (N : ℝ)⁻¹) with hβdef
  have hβnn : 0 ≤ K * (N : ℝ)⁻¹ := mul_nonneg hKnn (by positivity)
  have hβpow : β ^ (j - 1) = ENNReal.ofReal ((K * (N : ℝ)⁻¹) ^ (j - 1)) := by
    rw [hβdef]
    exact (ENNReal.ofReal_pow hβnn (j - 1)).symm
  have hreal_bound : (Fintype.card α : ℝ) * ((K * (N : ℝ)⁻¹) ^ (j - 1))
      ≤ (j : ℝ) * (2 * Real.exp 1 * K) ^ (j - 1) := by
    have h1 := mul_le_mul_of_nonneg_right hcard_alpha
      (pow_nonneg hβnn (j - 1))
    have hNpow : ((N : ℝ) ^ (j - 1)) * ((N : ℝ)⁻¹) ^ (j - 1) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hNpos.ne', one_pow]
    have hsimp : ((N : ℝ) ^ (j - 1) / ((j - 1).factorial : ℝ) * (j : ℝ) ^ j) *
        ((K * (N : ℝ)⁻¹) ^ (j - 1))
        = ((j : ℝ) ^ j / ((j - 1).factorial : ℝ)) * K ^ (j - 1) := by
      rw [mul_pow]
      have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
      calc ((N : ℝ) ^ (j - 1) / ((j - 1).factorial : ℝ) * (j : ℝ) ^ j) *
            (K ^ (j - 1) * ((N : ℝ)⁻¹) ^ (j - 1))
          = ((j : ℝ) ^ j / ((j - 1).factorial : ℝ)) *
              (K ^ (j - 1) * (((N : ℝ) ^ (j - 1)) * ((N : ℝ)⁻¹) ^ (j - 1))) := by
              ring
        _ = ((j : ℝ) ^ j / ((j - 1).factorial : ℝ)) * K ^ (j - 1) := by
              rw [hNpow, mul_one]
    have h2 : ((j : ℝ) ^ j / ((j - 1).factorial : ℝ)) * K ^ (j - 1)
        ≤ (j : ℝ) * (2 * Real.exp 1) ^ (j - 1) * K ^ (j - 1) :=
      mul_le_mul_of_nonneg_right (trkX2_pow_div_factorial_le hj)
        (pow_nonneg hKnn (j - 1))
    have h3 : (j : ℝ) * (2 * Real.exp 1) ^ (j - 1) * K ^ (j - 1)
        = (j : ℝ) * (2 * Real.exp 1 * K) ^ (j - 1) := by
      have hpow : (2 * Real.exp 1) ^ (j - 1) * K ^ (j - 1)
          = (2 * Real.exp 1 * K) ^ (j - 1) :=
        (mul_pow (2 * Real.exp 1) K (j - 1)).symm
      calc (j : ℝ) * (2 * Real.exp 1) ^ (j - 1) * K ^ (j - 1)
          = (j : ℝ) * ((2 * Real.exp 1) ^ (j - 1) * K ^ (j - 1)) := by ring
        _ = (j : ℝ) * (2 * Real.exp 1 * K) ^ (j - 1) := by rw [hpow]
    calc (Fintype.card α : ℝ) * ((K * (N : ℝ)⁻¹) ^ (j - 1))
        ≤ ((N : ℝ) ^ (j - 1) / ((j - 1).factorial : ℝ) * (j : ℝ) ^ j) *
            ((K * (N : ℝ)⁻¹) ^ (j - 1)) := h1
      _ = ((j : ℝ) ^ j / ((j - 1).factorial : ℝ)) * K ^ (j - 1) := by rw [hsimp]
      _ ≤ (j : ℝ) * (2 * Real.exp 1) ^ (j - 1) * K ^ (j - 1) := h2
      _ = (j : ℝ) * (2 * Real.exp 1 * K) ^ (j - 1) := h3
  -- assembly
  calc (sampleLaw N fIn W)
        {ω : Config N × Noise N |
          j ≤ (trkX2_component (trkX2_R c N) (trkX2_initX ω) i).card}
      ≤ (sampleLaw N fIn W) {ω : Config N × Noise N | trkX2_initX ω ∈ U} :=
        measure_mono hsub
    _ = (Measure.pi fun _ : Fin N => marginalX (initialMeasure fIn)) U :=
        trkX2_sampleLaw_initX_event hmass U hUmeas
    _ ≤ ∑ a : α, (Measure.pi fun _ : Fin N => marginalX (initialMeasure fIn)) (E a) :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _a : α, β ^ (j - 1) := by
        apply Finset.sum_le_sum
        intro a _
        exact trkX2_codeEvent_measure_le hc hN hj i hmass hfm hnn hC0 hm hκ hbound
          a.1.1 a.1.2.2 a.2.1 a.2.2
    _ = (Fintype.card α : ℝ≥0∞) * β ^ (j - 1) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ENNReal.ofReal ((Fintype.card α : ℝ) * ((K * (N : ℝ)⁻¹) ^ (j - 1))) := by
        rw [hβpow, ← ENNReal.ofReal_natCast (Fintype.card α),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg (Fintype.card α))]
    _ ≤ ENNReal.ofReal ((j : ℝ) * (2 * Real.exp 1 *
          trkX2_edgeLeafConst C0 κ c) ^ (j - 1)) := by
        apply ENNReal.ofReal_le_ofReal
        simpa [hKdef] using hreal_bound

end VPFPChaos.Tracking.X2
