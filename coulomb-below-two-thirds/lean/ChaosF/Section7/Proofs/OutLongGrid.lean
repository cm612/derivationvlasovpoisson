module

public import ChaosF.Section7.Proofs.OutLongData
public import ChaosF.Section7.Proofs.OutAllowanceSum
public import ChaosF.Section4.Proofs.FdiffInnerGrid

/-! # A deterministic launch grid for longer-step tests -/

@[expose] public section

namespace ChaosF.Proofs

open Set Finset S7

private abbrev OutLongGridIndex := (ℝ × ℕ) × (ℕ × Bool)

/-- Index zero denotes the outer step. A successor index denotes an auxiliary step. -/
private noncomputable def out_long_canon (T : ℝ) (N : ℕ) (k : OutLongGridIndex) : Step N :=
  let (te, j) := k.1
  let a := startOf (outerLen T N) j
  let b := endOf (outerLen T N) te j
  let ℓ := (nAux T N : ℝ) * innerLen T N
  match k.2.1 with
  | 0 => ⟨a, b, sch1 N, scd1 N, ∅, 0⟩
  | i + 1 => ⟨a + (i : ℝ) * ℓ, min (a + ((i : ℝ) + 1) * ℓ) b, scHm N, scd1 N, ∅, 0⟩

private lemma out_long_grid_scales (T : ℝ) (N : ℕ) (k : OutLongGridIndex) :
    ((out_long_canon T N k).h = sch1 N ∨ (out_long_canon T N k).h = scHm N) ∧
      (out_long_canon T N k).d = scd1 N := by
  obtain ⟨⟨te, j⟩, i, b⟩ := k
  cases i <;> simp [out_long_canon]

private lemma out_long_grid_aux_index {N : ℕ} (T : ℝ) (te : ℝ) (jo k : ℕ)
    (ho : 0 ≤ outerLen T N) (hi : 0 < innerLen T N) (haux : 1 ≤ nAux T N)
    (hk : (out_long_canon T N ((te, jo), k + 1, false)).a <
      (out_long_canon T N ((te, jo), k + 1, false)).b) :
    k < nSteps (innerLen T N) te := by
  have hauxR : (1 : ℝ) ≤ nAux T N := by exact_mod_cast haux
  have hk' : startOf (outerLen T N) jo + (k : ℝ) * ((nAux T N : ℝ) * innerLen T N) < te :=
    hk.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hstart : 0 ≤ startOf (outerLen T N) jo := by unfold startOf; positivity
  have hprod : innerLen T N ≤ (nAux T N : ℝ) * innerLen T N := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hauxR hi.le
  have hkt : (k : ℝ) * innerLen T N < te :=
    (mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)).trans_lt
      ((le_add_of_nonneg_left hstart).trans_lt hk')
  exact Nat.lt_ceil.mpr ((lt_div_iff₀ hi).mpr hkt)

/-- A single tested event carries the requested data at both orientations
of all outer and auxiliary steps before its observation time. -/
theorem out_long_grid_of (T pad Cf cf a : ℝ)
    (Q : ∀ {N : ℕ}, Step N → Env → Bool → Config N → Prop)
    (hsame : ∀ {N : ℕ} (I I' : Step N) (E : Env) (b : Bool) (z : Config N),
      I.a=I'.a → I.b=I'.b → I.h=I'.h → I.d=I'.d → Q I E b z → Q I' E b z)
    (h : ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N ≥ N₀, 2 ≤ N → ∀ I : Step N, (I.h = sch1 N ∨ I.h = scHm N) →
        I.d = scd1 N → I.InTime T → ∀ b,
        ∃ G : Set (Config N), SampleGood (a + 1) 1 (productLaw E.f (I.from' b) N) G ∧
          ∀ z ∈ G, Q I E b z) :
    ∃ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N ≥ N₀, 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ (R : Run N) jo J I,
        IsLong R E Z te J jo I → I.InTime T → ∀ b,
          Q I E b (Z (I.from' b)) := by
  classical
  by_cases hT : 0 < T
  swap
  · exact ⟨0, 0, fun E hE hET => (hT (hET ▸ hE.data.T_pos)).elim⟩
  obtain ⟨Ng, hg⟩ := h
  obtain ⟨Np, hpart⟩ := partition_lengths_proof T hT
  obtain ⟨Nt, hNt⟩ := exists_nat_ge T
  obtain ⟨Ne, hexp⟩ := fdiff_poly_times_exp 20
  refine ⟨20, max 3 (max Ng (max Np (max Nt Ne))), ?_⟩
  intro E hE hET N hN hN2
  have hN3 : 3 ≤ N := by omega
  have hn := (show (3 : ℝ) ≤ N by exact_mod_cast hN3)
  have hTN : T ≤ (N : ℝ) := hNt.trans (by exact_mod_cast (show Nt ≤ N by omega))
  obtain ⟨_, hNum, _, _, _, hInner, _, _, hOuter⟩ := hpart N (by omega)
  have hi : 0 < innerLen T N := (half_pos (powScale_pos _ (by omega))).trans_le hInner.1
  have hNumR : (1 : ℝ) ≤ nInner T N := by exact_mod_cast hNum
  have hio : innerLen T N ≤ outerLen T N := by
    rw [hOuter]
    exact le_mul_of_one_le_left hi.le hNumR
  have ho : 0 < outerLen T N := hi.trans_le hio
  have haux : 1 ≤ nAux T N :=
    (floor_partition (scHm N) (innerLen T N) hi
      (hInner.2.trans (out_allowance_scales hN2).2.1)).1
  let M := nSteps (innerLen T N) T
  let K₀ : Finset OutLongGridIndex :=
    ((fdiffObsSet T N).product (range M)).product ((range (M + 1)).product univ)
  let C := out_long_canon T N
  let K := K₀.filter (fun k => (C k).InTime T)
  let t := fun k : OutLongGridIndex => (C k).from' k.2.2
  have hcard : (K.card : ℝ) ≤ (N : ℝ) ^ 20 := by
    have hcard₀ : (K.card : ℝ) ≤ K₀.card := by exact_mod_cast card_filter_le _ _
    have hM : (M : ℝ) ≤ (N : ℝ) ^ 3 := fdiff_nSteps_bound T N hN3 hT hTN hInner.1
    have hM1 : (M : ℝ) + 1 ≤ (N : ℝ) ^ 4 := by
      rw [pow_succ]
      have hOne : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ (by linarith only [hn])
      nlinarith only [hOne, hM, mul_le_mul_of_nonneg_right hn (show 0 ≤ (N : ℝ) ^ 3 by positivity)]
    have hcardEq : K₀.card = ((fdiffObsSet T N).card * M) * ((M + 1) * 2) := by
      change (((fdiffObsSet T N) ×ˢ range M) ×ˢ
        (range (M + 1) ×ˢ (univ : Finset Bool))).card = _
      rw [Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_range,
        Finset.card_range, Finset.card_univ, Fintype.card_bool]
    refine hcard₀.trans ?_
    rw [hcardEq]
    push_cast
    calc
      _ ≤ ((N : ℝ) ^ 12 * (N : ℝ) ^ 3) * ((N : ℝ) ^ 4 * (N : ℝ)) := by
        gcongr
        · exact fdiff_obs_card T N hN3 hT hTN
        · linarith only [hn]
      _ = _ := by ring
  have hTest (k : OutLongGridIndex) (hk : k ∈ K) : ∃ G : Set (Config N),
      SampleGood (a + 1) 1 (productLaw E.f (t k) N) G ∧
        ∀ z ∈ G, Q (C k) E k.2.2 z :=
    hg E hE hET N (by omega) hN2 (C k) (out_long_grid_scales T N k).1
      (out_long_grid_scales T N k).2 (mem_filter.mp hk).2 k.2.2
  let G := fun k => if hk : k ∈ K then Classical.choose (hTest k hk) else univ
  have hGood k (hk : k ∈ K) : SampleGood (a + 1) 1 (productLaw E.f (t k) N) (G k) := by
    simpa only [G, dite_eq_left hk] using (Classical.choose_spec (hTest k hk)).1
  have hTime k (hk : k ∈ K) : t k ∈ Icc 0 E.T :=
    hET.symm ▸ (price_step_ends (mem_filter.mp hk).2 k.2.2).1
  obtain ⟨Q, H, hQ, hH, hpass⟩ := fdiff_test_lift E a K t G 20 hcard
    (hexp N (by omega) hN2) hTime hGood
  refine ⟨Q, H, hQ, hH, ?_⟩
  intro te hte Z hZ hPass R jo J I hI ht b
  have hObs := fdiff_obs_mem T hN2 hT te (hET ▸ hte)
  have hteT := (fdiff_obs_inTime T hN2 hT te hObs).2
  have hMte : nSteps (innerLen T N) te ≤ M :=
    Nat.ceil_mono (div_le_div_of_nonneg_right hteT hi.le)
  have hjoE : jo < nSteps (outerLen E.T N) te := by
    cases hI with
    | outer hj => exact hj
    | aux _ hj _ => exact hj
  have hjo : jo < M := by
    have hj : jo < nSteps (outerLen T N) te := hET ▸ hjoE
    have hquot : te / outerLen T N ≤ te / innerLen T N :=
      div_le_div_of_nonneg_left (fdiff_obs_inTime T hN2 hT te hObs).1 hi hio
    exact (hj.trans_le (Nat.ceil_mono hquot)).trans_le hMte
  obtain ⟨e, he, ha, hb, hh, hd, hte'⟩ : ∃ e : ℕ, e < M + 1 ∧
      (C ((te, jo), e, b)).a = I.a ∧ (C ((te, jo), e, b)).b = I.b ∧
      (C ((te, jo), e, b)).h = I.h ∧ (C ((te, jo), e, b)).d = I.d ∧ I.b ≤ te := by
    cases hI with
    | outer _ =>
      refine ⟨0, by omega, ?_, ?_, rfl, rfl, min_le_right _ _⟩ <;>
        simp [C, out_long_canon, outStep, hET]
    | aux k _ hab =>
      have hk : (C ((te, jo), k + 1, false)).a < (C ((te, jo), k + 1, false)).b := by
        simpa only [C, out_long_canon, auxStep, hET] using hab
      have hkM := (out_long_grid_aux_index T te jo k ho.le hi haux hk).trans_le hMte
      refine ⟨k + 1, by omega, ?_, ?_, rfl, rfl, (min_le_right _ _).trans (min_le_right _ _)⟩ <;>
        simp [C, out_long_canon, auxStep, hET]
  let k : OutLongGridIndex := ((te, jo), e, b)
  have htC : (C k).InTime T := ⟨ha.symm ▸ ht.start, by rw [ha, hb]; exact ht.order,
    hb.symm ▸ ht.stop, by rw [ha, hb, hh]; exact ht.length⟩
  have hk : k ∈ K := mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_product.mpr ⟨hObs, mem_range.mpr hjo⟩, mem_product.mpr ⟨mem_range.mpr he, mem_univ _⟩⟩, htC⟩
  have htEq : t k = I.from' b := by
    change (C k).from' b = I.from' b
    cases b
    · exact ha
    · exact hb
  have htTe : t k ≤ te := htEq.trans_le (by cases b <;> simp [Step.from', hte', ht.order.trans hte'])
  have hz := hpass te hte Z hZ hPass k hk htTe
  have hz' : Z (t k) ∈ Classical.choose (hTest k hk) := by simpa only [G, dite_eq_left hk] using hz
  have hData := (Classical.choose_spec (hTest k hk)).2 _ hz'
  rw [htEq] at hData
  exact hsame (C k) I E b _ ha hb hh hd hData

theorem out_long_grid (χ : ℝ → ℝ) (T pad Cf cf a B : ℝ) (_ha : 0 < a) (m : ℕ)
    (h : ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N ≥ N₀, 2 ≤ N → ∀ I : Step N, (I.h = sch1 N ∨ I.h = scHm N) →
        I.d = scd1 N → I.InTime T → ∀ b,
        ∃ G : Set (Config N), SampleGood (a + 1) 1 (productLaw E.f (I.from' b) N) G ∧
          ∀ z ∈ G, out_LongData I E χ b z B (B * logScale N ^ m)) :
    ∃ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N ≥ N₀, 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ (R : Run N) jo J I,
        IsLong R E Z te J jo I → I.InTime T → ∀ b,
          out_LongData I E χ b (Z (I.from' b)) B (B * logScale N ^ m) :=
  out_long_grid_of T pad Cf cf a (fun {N} I E b z => out_LongData I E χ b z B (B * logScale N ^ m))
    (fun I I' E b z => out_long_data_same I I' E χ b z B _) h

end ChaosF.Proofs
