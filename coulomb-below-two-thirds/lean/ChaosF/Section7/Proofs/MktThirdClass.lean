module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.MktThirdLaunch
public import ChaosF.Section7.Proofs.TclClass

/-! # Job MKt, clause `third`: the class lemma for the triples -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set MeasureTheory Classical
open scoped ENNReal

/-- The visit event without speed restriction is measurable. -/
theorem mkt_visit_meas0 {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {s : ℝ} (hs : s ∈ paddedWindow T pad) (a e r : ℝ)
    (hI : Icc a e ⊆ paddedWindow T pad) :
    MeasurableSet {x : Phase × Phase | ∃ t ∈ Icc a e, ‖(φ t s x.1).1 - (φ t s x.2).1‖ ≤ r} := by
  have hm : ∀ n : ℕ, MeasurableSet {x : Phase × Phase | ∃ t ∈ Icc a e,
      ‖(φ t s x.1).1 - (φ t s x.2).1‖ ≤ r ∧ ‖(φ t s x.1).2 - (φ t s x.2).2‖ ≤ n} := fun n =>
    tcl_visit_meas hφ hs a e r n hI
  refine (congrArg MeasurableSet ?_).mp (MeasurableSet.iUnion hm)
  ext x
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, t, ht, h1, -⟩
    exact ⟨t, ht, h1⟩
  · rintro ⟨t, ht, h1⟩
    obtain ⟨n, hn⟩ := exists_nat_ge ‖(φ t s x.1).2 - (φ t s x.2).2‖
    exact ⟨n, t, ht, h1, hn⟩

/-- The class of marks of the clause `third`. -/
def mkt_third_Q (F : Pred) (N : ℕ) (s t₁ t₂ D u : ℝ) (w : Fin 3 → Phase) : Prop :=
  (∀ k, ‖(w k).2‖ ≤ logScale N ^ 2) ∧ ‖(w 0).1 - (w 1).1‖ ≤ D ∧ ‖(w 1).2 - (w 2).2‖ ≤ 2 * u ∧
  ∃ t ∈ Icc t₁ t₂, ‖(F.E.φ t s (w 0)).1 - (F.E.φ t s (w 2)).1‖ ≤ 5 * scRf N

set_option maxHeartbeats 800000 in
/-- The mass condition of `tcl_class` for the classes of the clause `third`. -/
theorem mkt_third_cond (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ C1 C2 : ℝ, 0 < C1 ∧ 0 < C2 ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (back : Bool) (t₁ u : ℝ), N₀ ≤ N →
      F.Setup (L.I.from' back) P Bs T pad Cf cf N → scRf N ≤ L.h' → L.h' ≤ powScale (-204288) N → F.α ≤ t₁ →
      t₁ + 8 * L.h' ≤ F.α + scTau N → L.I.from' back ∈ Icc t₁ (t₁ + 8 * L.h') → scRf N / L.h' ≤ u → 0 ≤ u →
      MeasurableSet {w | mkt_third_Q F N (L.I.from' back) t₁ (t₁ + 8 * L.h') (40 * (logScale N ^ 2 * L.h')) u w} ∧
      (∀ w (ξ : Pos), ‖ξ‖ ≤ 3 →
        mkt_third_Q F N (L.I.from' back) t₁ (t₁ + 8 * L.h') (30 * (logScale N ^ 2 * L.h')) u w →
        mkt_third_Q F N (L.I.from' back) t₁ (t₁ + 8 * L.h') (40 * (logScale N ^ 2 * L.h')) u
          (Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2))) ∧
      0 ≤ (N : ℝ) ^ 3 * ((C1 * logScale N ^ 9 * L.h' * scRf N ^ 2) *
        (C2 * logScale N ^ 2 * L.h' * scRf N ^ 2 * u ^ 3)) ∧
      (N : ℝ≥0∞) ^ (1 + 2) * (Measure.pi fun _ : Fin (1 + 2) => RepulsiveChaos.markLaw F.E.f (L.I.from' back))
        {w | mkt_third_Q F N (L.I.from' back) t₁ (t₁ + 8 * L.h') (40 * (logScale N ^ 2 * L.h')) u w ∧
          scBf N / 4 ≤ ‖(F.E.φ F.α (L.I.from' back) (w 0) - F.E.φ F.α (L.I.from' back) (w 1)).2‖ ∧
          ∃ t ∈ Icc F.α F.θ, L.I.b - scRf N / scBf N ≤ t ∧ t ≤ L.T' + scRf N / scBf N ∧
          ‖(F.E.φ t (L.I.from' back) (w 0) - F.E.φ t (L.I.from' back) (w 1)).1‖ ≤ 20 * scRf N}
        ≤ ENNReal.ofReal ((N : ℝ) ^ 3 * ((C1 * logScale N ^ 9 * L.h' * scRf N ^ 2) *
          (C2 * logScale N ^ 2 * L.h' * scRf N ^ 2 * u ^ 3))) := by
  obtain ⟨C1, hC1, N₂, hfib1⟩ := mkt_fibre_launch P hP Bs T pad Cf cf
  obtain ⟨C2, hC2, N₃, hfib2⟩ := mkt_fibre_vel P hP Bs T pad Cf cf
  obtain ⟨N₆, hpad⟩ := arr_probe_window P Bs T pad Cf cf
  refine ⟨C1, C2, hC1, hC2, N₂ + N₃ + N₆ + 3, fun F N L back t₁ u hN hS hRh hh'up ht1 ht2 hsI hulo hu0 => ?_⟩
  have h3 : 3 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨hL1, -, -⟩ := tasm_logScale N h3
  have hL2 : 1 ≤ logScale N ^ 2 := one_le_pow₀ hL1
  have hL0 : 0 ≤ logScale N := zero_le_one.trans hL1
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hN0 _
  have hh'0 : 0 < L.h' := hR.trans_le hRh
  have hτpad := (hpad F N (L.I.from' back) (by omega) hS).1
  have hsp : L.I.from' back ∈ paddedWindow F.E.T pad := by
    have hp := hS.env.data.pad_pos
    exact ⟨by linarith [hS.ok.start, hS.mem.1], by linarith [hS.ok.stop, hS.mem.2]⟩
  have : IsProbabilityMeasure (RepulsiveChaos.markLaw F.E.f (L.I.from' back)) :=
    (dns_markLaw_facts hS.env.data.toDensData _ hsp).1
  have hM1 : 0 ≤ C1 * logScale N ^ 9 * L.h' * scRf N ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hC1.le (pow_nonneg hL0 _)) hh'0.le) (sq_nonneg _)
  have hM2 : 0 ≤ C2 * logScale N ^ 2 * L.h' * scRf N ^ 2 * u ^ 3 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC2.le (pow_nonneg hL0 _)) hh'0.le) (sq_nonneg _))
      (pow_nonneg hu0 _)
  have hLh : 0 ≤ logScale N ^ 2 * L.h' := mul_nonneg (by positivity) hh'0.le
  have hp := hS.env.data.pad_pos
  have hJ : Icc t₁ (t₁ + 8 * L.h') ⊆ paddedWindow F.E.T pad := fun t ht =>
    ⟨by linarith [hS.ok.start, ht.1], by linarith [hS.ok.order, hS.ok.stop, ht.2]⟩
  have hJ2 : Icc F.α F.θ ⊆ paddedWindow F.E.T pad := fun t ht =>
    ⟨by linarith [hS.ok.start, ht.1], by linarith [hS.ok.stop, ht.2]⟩
  have hαp : F.α ∈ paddedWindow F.E.T pad := hJ2 ⟨le_rfl, hS.mem.1.trans hS.mem.2⟩
  have hφα := (coarse_reference_transport hS.env.data hS.env.flow hsp hαp).1
  have hv (k : Fin 3) : Measurable fun w : Fin 3 → Phase => (w k).2 := (measurable_pi_apply k).snd
  have hx (k : Fin 3) : Measurable fun w : Fin 3 → Phase => (w k).1 := (measurable_pi_apply k).fst
  have hsp3 : MeasurableSet {w : Fin 3 → Phase | ∀ k, ‖(w k).2‖ ≤ logScale N ^ 2} := by
    have : {w : Fin 3 → Phase | ∀ k, ‖(w k).2‖ ≤ logScale N ^ 2} = ⋂ k, {w | ‖(w k).2‖ ≤ logScale N ^ 2} := by
      ext w; simp
    rw [this]
    exact MeasurableSet.iInter fun k => measurableSet_le (hv k).norm measurable_const
  have hvis : MeasurableSet {w : Fin 3 → Phase | ∃ t ∈ Icc t₁ (t₁ + 8 * L.h'),
      ‖(F.E.φ t (L.I.from' back) (w 0)).1 - (F.E.φ t (L.I.from' back) (w 2)).1‖ ≤ 5 * scRf N} :=
    (mkt_visit_meas0 hS.env.flow hsp t₁ (t₁ + 8 * L.h') (5 * scRf N) hJ).preimage
      (f := fun w : Fin 3 → Phase => (w 0, w 2))
      ((measurable_pi_apply (0 : Fin 3)).prodMk (measurable_pi_apply (2 : Fin 3)))
  have hQm : MeasurableSet {w | mkt_third_Q F N (L.I.from' back) t₁ (t₁ + 8 * L.h') (40 * (logScale N ^ 2 * L.h')) u w} := by
    unfold mkt_third_Q
    exact hsp3.inter ((measurableSet_le ((hx 0).sub (hx 1)).norm measurable_const).inter
      ((measurableSet_le ((hv 1).sub (hv 2)).norm measurable_const).inter hvis))
  refine ⟨hQm, ?_, ?_, ?_⟩
  · intro w ξ hξ hw
    unfold mkt_third_Q at hw ⊢
    obtain ⟨hsw, hd, hvv, hvi⟩ := hw
    have h0 : Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2) 0 = w 0 :=
      Function.update_of_ne (by decide) _ _
    have h2 : Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2) 2 = w 2 :=
      Function.update_of_ne (by decide) _ _
    have h1 : Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2) 1 = ((w 1).1 + scRf N • ξ, (w 1).2) :=
      Function.update_self _ _ _
    refine ⟨fun k => ?_, ?_, by rwa [h1, h2], by rwa [h0, h2]⟩
    · by_cases hk : k = 1
      · subst hk; rw [h1]; exact hsw 1
      · rw [Function.update_of_ne hk]; exact hsw k
    · rw [h0, h1]
      have h4 : ‖scRf N • ξ‖ ≤ 3 * (logScale N ^ 2 * L.h') := by
        rw [norm_smul, Real.norm_of_nonneg hR.le]
        have h5 : scRf N ≤ logScale N ^ 2 * L.h' := hRh.trans (le_mul_of_one_le_left hh'0.le hL2)
        have := mul_le_mul h5 hξ (norm_nonneg _) hLh
        linarith
      have h6 := norm_sub_le ((w 0).1 - (w 1).1) (scRf N • ξ)
      rw [sub_sub] at h6
      change ‖(w 0).1 - ((w 1).1 + scRf N • ξ)‖ ≤ _
      linarith
  · exact mul_nonneg (by positivity) (mul_nonneg hM1 hM2)
  · have hsub : {w : Fin 3 → Phase | mkt_third_Q F N (L.I.from' back) t₁ (t₁ + 8 * L.h') (40 * (logScale N ^ 2 * L.h')) u w ∧
        scBf N / 4 ≤ ‖(F.E.φ F.α (L.I.from' back) (w 0) - F.E.φ F.α (L.I.from' back) (w 1)).2‖ ∧
        ∃ t ∈ Icc F.α F.θ, L.I.b - scRf N / scBf N ≤ t ∧ t ≤ L.T' + scRf N / scBf N ∧
        ‖(F.E.φ t (L.I.from' back) (w 0) - F.E.φ t (L.I.from' back) (w 1)).1‖ ≤ 20 * scRf N} ⊆
        {w : Fin 3 → Phase |
          mkt_third_p F N (L.I.from' back) (40 * (logScale N ^ 2 * L.h')) (w 0) (w 1) ∧
          mkt_third_q F N (L.I.from' back) t₁ (t₁ + 8 * L.h') u (w 0) (w 1) (w 2)} := by
      rintro w ⟨hw, hfast, t, ht, -, -, hx⟩
      unfold mkt_third_Q at hw
      obtain ⟨hsw, hd, hvv, hvi⟩ := hw
      exact ⟨⟨hsw 0, hsw 1, hd, hfast, t, ht, hx⟩, hsw 2, hvv, hvi⟩
    have hpm : MeasurableSet {x : Phase × Phase |
        mkt_third_p F N (L.I.from' back) (40 * (logScale N ^ 2 * L.h')) x.1 x.2} := by
      unfold mkt_third_p
      have h4 : MeasurableSet {x : Phase × Phase | ∃ t ∈ Icc F.α F.θ,
          ‖(F.E.φ t (L.I.from' back) x.1 - F.E.φ t (L.I.from' back) x.2).1‖ ≤ 20 * scRf N} := by
        simp only [Prod.fst_sub]
        exact mkt_visit_meas0 hS.env.flow hsp F.α F.θ (20 * scRf N) hJ2
      have h1 : MeasurableSet {x : Phase × Phase | ‖x.1.2‖ ≤ logScale N ^ 2} :=
        measurableSet_le (measurable_snd.comp measurable_fst).norm measurable_const
      have h2 : MeasurableSet {x : Phase × Phase | ‖x.2.2‖ ≤ logScale N ^ 2} :=
        measurableSet_le (measurable_snd.comp measurable_snd).norm measurable_const
      have h3' : MeasurableSet {x : Phase × Phase | ‖x.1.1 - x.2.1‖ ≤ 40 * (logScale N ^ 2 * L.h')} :=
        measurableSet_le ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)).norm
          measurable_const
      have h5 : MeasurableSet {x : Phase × Phase | scBf N / 4 ≤
          ‖(F.E.φ F.α (L.I.from' back) x.1 - F.E.φ F.α (L.I.from' back) x.2).2‖} :=
        measurableSet_le measurable_const
          (measurable_snd.comp ((hφα.measurable.comp measurable_fst).sub (hφα.measurable.comp measurable_snd))).norm
      exact h1.inter (h2.inter (h3'.inter (h5.inter h4)))
    have hSm : MeasurableSet {w : Fin 3 → Phase |
        mkt_third_p F N (L.I.from' back) (40 * (logScale N ^ 2 * L.h')) (w 0) (w 1) ∧
        mkt_third_q F N (L.I.from' back) t₁ (t₁ + 8 * L.h') u (w 0) (w 1) (w 2)} := by
      have hp01 := hpm.preimage (f := fun w : Fin 3 → Phase => (w 0, w 1))
        ((measurable_pi_apply (0 : Fin 3)).prodMk (measurable_pi_apply (1 : Fin 3)))
      have hq3 : MeasurableSet {w : Fin 3 → Phase |
          mkt_third_q F N (L.I.from' back) t₁ (t₁ + 8 * L.h') u (w 0) (w 1) (w 2)} := by
        unfold mkt_third_q
        exact (measurableSet_le (hv 2).norm measurable_const).inter
          ((measurableSet_le ((hv 1).sub (hv 2)).norm measurable_const).inter hvis)
      exact hp01.inter hq3
    have hf := mkt_fubini_dep (RepulsiveChaos.markLaw F.E.f (L.I.from' back))
      (mkt_third_p F N (L.I.from' back) (40 * (logScale N ^ 2 * L.h')))
      (mkt_third_q F N (L.I.from' back) t₁ (t₁ + 8 * L.h') u) _ _ hSm hpm
      (fun x => hfib1 F N (L.I.from' back) (40 * (logScale N ^ 2 * L.h')) L.h' x (by omega) hS hRh hh'up
        (by linarith) (by linarith))
      (fun x y hxy => hfib2 F N (L.I.from' back) (40 * (logScale N ^ 2 * L.h')) L.h' t₁ u x y (by omega) hS
        hRh hh'up (by linarith) ht1 ht2 hsI hulo hxy)
    refine (mul_le_mul_right ((measure_mono hsub).trans hf) _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _), ← ENNReal.ofReal_mul hM1,
      ← ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg _) _)]

end ChaosF.Proofs
