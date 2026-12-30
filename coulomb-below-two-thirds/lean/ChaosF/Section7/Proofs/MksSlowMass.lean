module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.MksSlowFib
public import ChaosF.Section7.Proofs.TasmMore

/-! # `mks_slow`, the masses: pairs, marked third label, slow fourth label. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set MeasureTheory Classical
open scoped ENNReal

/-- The pair of a fine event: speeds, launch velocities within `V`, a visit within `20R`. -/
def mks_p (F : Pred) (N : ℕ) (s V : ℝ) (x y : Phase) : Prop :=
  ‖x.2‖ ≤ logScale N ^ 2 ∧ ‖y.2‖ ≤ logScale N ^ 2 ∧ ‖x.2 - y.2‖ ≤ V ∧
  ∃ t ∈ Icc F.α F.θ, ‖(F.E.φ t s x).1 - (F.E.φ t s y).1‖ ≤ 20 * scRf N

/-- The marked pair on the window `[t₁, t₁ + 8h']`. -/
def mks_qm (F : Pred) (N : ℕ) (s t₁ h' : ℝ) (x z : Phase) : Prop :=
  ‖x.2‖ ≤ logScale N ^ 2 ∧ ‖z.2‖ ≤ logScale N ^ 2 ∧
  ∃ t ∈ Icc t₁ (t₁ + 8 * h'), ‖(F.E.φ t s x).1 - (F.E.φ t s z).1‖ ≤ 5 * scRf N

/-- The number of dyadic shells of a slow encounter. -/
noncomputable def mks_K (N : ℕ) : ℕ := ⌈2 * (1 : ℝ) * Real.log N⌉₊ + 1

theorem mks_K_le (N : ℕ) (h3 : 3 ≤ N) : (mks_K N : ℝ) ≤ 4 * logScale N := by
  have h1 := tasm_dyadic_card N h3 1 zero_le_one
  have h2 := (tasm_logScale N h3).2.1
  unfold mks_K
  linarith

/-- The classes of triples with two of the launch velocities within `2u`. -/
def mks_S1 (F : Pred) (N : ℕ) (s t₁ h' um : ℝ) (e : Fin 3) (w : Fin 3 → Phase) : Prop :=
  mks_p F N s (if e = 0 then 2 * um else 2 * logScale N ^ 2) (w 0) (w 1) ∧ (mks_qm F N s t₁ h' (w 0) (w 2) ∧
    (e = 0 ∨ ‖(w (if e = 1 then 0 else 1)).2 - (w 2).2‖ ≤ 2 * um))

/-- The classes of four labels: the fourth is a slow partner of the label `0` or `2`. -/
def mks_S2 (F : Pred) (N : ℕ) (s t₁ h' a b h d um : ℝ) (e : Fin 2) (w : Fin 4 → Phase) : Prop :=
  mks_p F N s (2 * logScale N ^ 2) (w 0) (w 1) ∧ mks_qm F N s t₁ h' (w 0) (w 2) ∧
    mks_E F s a b h d um (mks_K N) (w (if e = 0 then 0 else 2)) (w 3)

theorem mks_hvm {n : ℕ} (i j : Fin n) (r : ℝ) :
    MeasurableSet {w : Fin n → Phase | ‖(w i).2 - (w j).2‖ ≤ r} :=
  measurableSet_le ((measurable_snd.comp (measurable_pi_apply i)).sub
    (measurable_snd.comp (measurable_pi_apply j))).norm measurable_const

theorem mks_hwm {n : ℕ} (i j : Fin n) (R : Phase → Phase → Prop) (hR : MeasurableSet {x : Phase × Phase | R x.1 x.2}) :
    MeasurableSet {w : Fin n → Phase | R (w i) (w j)} :=
  hR.preimage (f := fun w : Fin n → Phase => (w i, w j)) ((measurable_pi_apply i).prodMk (measurable_pi_apply j))

theorem mks_pm {T pad : ℝ} {F : Pred} (hφ : ReferenceFlow T pad F.E.f F.E.φ) {s : ℝ}
    (hs : s ∈ paddedWindow T pad) (N : ℕ) (V : ℝ) (hI : Icc F.α F.θ ⊆ paddedWindow T pad) :
    MeasurableSet {x : Phase × Phase | mks_p F N s V x.1 x.2} := by
  have hs1 : Measurable (fun x : Phase × Phase => ‖x.1.2‖) := (measurable_snd.comp measurable_fst).norm
  have hs2 : Measurable (fun x : Phase × Phase => ‖x.2.2‖) := (measurable_snd.comp measurable_snd).norm
  have hs12 : Measurable (fun x : Phase × Phase => ‖x.1.2 - x.2.2‖) :=
    ((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd)).norm
  exact (measurableSet_le hs1 measurable_const).inter ((measurableSet_le hs2 measurable_const).inter
    ((measurableSet_le hs12 measurable_const).inter (mkt_visit_meas0 hφ hs _ _ _ hI)))

theorem mks_qmm {T pad : ℝ} {F : Pred} (hφ : ReferenceFlow T pad F.E.f F.E.φ) {s : ℝ}
    (hs : s ∈ paddedWindow T pad) (N : ℕ) (t₁ h' : ℝ) (hI : Icc t₁ (t₁ + 8 * h') ⊆ paddedWindow T pad) :
    MeasurableSet {x : Phase × Phase | mks_qm F N s t₁ h' x.1 x.2} := by
  have hs1 : Measurable (fun x : Phase × Phase => ‖x.1.2‖) := (measurable_snd.comp measurable_fst).norm
  have hs2 : Measurable (fun x : Phase × Phase => ‖x.2.2‖) := (measurable_snd.comp measurable_snd).norm
  exact (measurableSet_le hs1 measurable_const).inter ((measurableSet_le hs2 measurable_const).inter
    (mkt_visit_meas0 hφ hs _ _ _ hI))

set_option maxHeartbeats 800000 in
/-- **Masses of the slow classes**, and the fibre of the slow encounter. -/
theorem mks_slow_mass (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ A A' : ℝ, 0 < A ∧ 0 < A' ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (back : Bool) (Λ t₁ : ℝ),
      N₀ ≤ N → F.Setup (L.I.from' back) P Bs T pad Cf cf N → L.Ok F Λ → L.Outer →
      F.α ≤ t₁ → t₁ + 8 * L.h' ≤ F.α + scTau N →
      (∀ w : Phase, RepulsiveChaos.markLaw F.E.f (L.I.from' back)
          {w' | mks_E F (L.I.from' back) L.I.a L.I.b L.I.h L.I.d (scum N) (mks_K N) w w'} ≤
            ENNReal.ofReal ((N : ℝ) ^ (-1 - (1 / 5 : ℝ)))) ∧
      (∀ e : Fin 3, (Measure.pi fun _ : Fin 3 => RepulsiveChaos.markLaw F.E.f (L.I.from' back))
          {w | mks_S1 F N (L.I.from' back) t₁ L.h' (scum N) e w} ≤
        ENNReal.ofReal (A * (logScale N ^ 4 * (scTau N * scRf N ^ 2 * L.h' * scRf N ^ 2) * scum N ^ 3))) ∧
      (∀ e : Fin 2, (Measure.pi fun _ : Fin 4 => RepulsiveChaos.markLaw F.E.f (L.I.from' back))
          {w | mks_S2 F N (L.I.from' back) t₁ L.h' L.I.a L.I.b L.I.h L.I.d (scum N) e w} ≤
        ENNReal.ofReal (A' * (logScale N ^ 5 * (scTau N * scRf N ^ 2 * L.h' * scRf N ^ 2) *
          (L.I.h * scum N ^ 4 * L.I.d ^ 2)))) := by
  obtain ⟨Cp, hCp, N₃, hfp⟩ := tcl_fibre' P hP Bs T pad Cf cf
  obtain ⟨Cm, hCm, N₄, hfm⟩ := mks_fib_mix P hP Bs T pad Cf cf
  obtain ⟨Ce, hCe, N₅, hfe⟩ := mks_fib_E P hP Bs T pad Cf cf
  obtain ⟨N₆, hlev⟩ := tasm_level (10 * Cf)
  obtain ⟨N₈, hpad⟩ := arr_probe_window P Bs T pad Cf cf
  obtain ⟨N₉, hscales⟩ := pth_work_scales Cf
  obtain ⟨M₁, hRτ⟩ := tasm_pow_le 80 (-501919) (-163447) (by norm_num)
  obtain ⟨M₂, hτu⟩ := tasm_pow_le Cf (-100194) (-63253) (by norm_num)
  obtain ⟨M₃, hlogK⟩ := tasm_log_le (4 * Ce) (by positivity) 1 (1 / 20) (by norm_num)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 400 * 625 * 8 * 25 * 5 * Cp ^ 2 + 400 * 5 * Cp * Cm := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  obtain ⟨A', hA'⟩ : ∃ A' : ℝ, A' = 400 * 5 * 8 * 25 * 5 * 4 * Cp ^ 2 * Ce := ⟨_, rfl⟩
  have hA'0 : 0 < A' := by rw [hA']; positivity
  refine ⟨A, A', hA0, hA'0, N₃ + N₄ + N₅ + N₆ + N₈ + N₉ + M₁ + M₂ + M₃ + 10,
    fun F N L back Λ t₁ hN hS hL hOut ht1 ht2 => ?_⟩
  have h3 : 3 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hsp : L.I.from' back ∈ paddedWindow F.E.T pad := by
    have hp := hS.env.data.pad_pos
    exact ⟨by linarith [hS.ok.start, hS.mem.1], by linarith [hS.ok.stop, hS.mem.2]⟩
  have hprob : IsProbabilityMeasure (RepulsiveChaos.markLaw F.E.f (L.I.from' back)) :=
    (dns_markLaw_facts hS.env.data.toDensData _ hsp).1
  -- scales
  obtain ⟨hL1, hlogL, -⟩ := tasm_logScale N h3
  have hL2 : 1 ≤ logScale N ^ 2 := one_le_pow₀ hL1
  have hL0 : 0 ≤ logScale N := zero_le_one.trans hL1
  have hlog1 := tcl_log_ge_one N h3
  have hlog0 : 0 ≤ Real.log N := zero_le_one.trans hlog1
  obtain ⟨hh'0, hhh, h8, hRh, -⟩ := hlev F N L _ (by omega) hL
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hN0 _
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hN0 _
  have hτpad := (hpad F N (L.I.from' back) (by omega) hS).1
  have hCf := hS.env.data.C_pos
  have hCτ : Cf * scTau N ≤ 1 / 4 := by
    have := (hscales N (by omega) hS.two).1
    have hB1 : scBf N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eta])
    have : 0 ≤ scRf N / scTau N := div_nonneg hR.le hτ.le
    linarith
  obtain ⟨um, hum⟩ : ∃ um : ℝ, um = scum N := ⟨_, rfl⟩
  have hum' : um = powScale (-63253) N := by
    rw [hum]; unfold scum scu0 powScale
    rw [← Real.rpow_add hN0]; congr 1; push_cast; ring
  have hu0 : 0 < um := by rw [hum']; exact Real.rpow_pos_of_pos hN0 _
  have hu1 : um ≤ 1 := by
    rw [hum']; exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eta])
  have hCu : Cf * scTau N ≤ um := by rw [hum']; exact hτu N (by omega)
  have hR80 : 80 * scRf N ≤ scTau N * um := by
    have e : scTau N * um = powScale (-163447) N := by
      rw [hum']; unfold scTau powScale
      rw [← Real.rpow_add hN0]; congr 1; push_cast; ring
    rw [e]; exact hRτ N (by omega)
  have hRτ1 : scRf N ≤ scTau N := by
    have := mul_le_mul_of_nonneg_left hu1 hτ.le
    linarith
  have hR80τ : 80 * scRf N ≤ scTau N := hR80.trans (mul_le_of_le_one_right hτ.le hu1)
  have hR1 : 80 * scRf N ≤ 1 := by
    have h1 : scTau N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eta])
    have := mul_le_mul h1 hu1 hu0.le zero_le_one
    linarith
  have hhI : L.I.h = powScale (-219583) N := hOut.1
  have hdI : L.I.d = powScale (-390269) N := hOut.2.1
  have hh0 : 0 < L.I.h := by rw [hhI]; exact Real.rpow_pos_of_pos hN0 _
  have hd0 : 0 < L.I.d := by rw [hdI]; exact Real.rpow_pos_of_pos hN0 _
  have hhτ : L.I.h ≤ scTau N := by linarith
  have hCh : 6 * Cf * scTau N * L.I.h ≤ 1 := by
    have h1 : L.I.h ≤ 1 / 8 := by
      have : scTau N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eta])
      linarith
    have := mul_le_mul hCτ h1 hh0.le (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have e : 6 * Cf * scTau N * L.I.h = 6 * ((Cf * scTau N) * L.I.h) := by ring
    linarith
  have hab : L.I.a ≤ L.I.b := hL.order
  have haθ : L.I.a ∈ Icc F.α F.θ := ⟨hL.start, (hab.trans hL.suffix).trans hL.stop⟩
  have hbθ : L.I.b ≤ F.θ := hL.suffix.trans hL.stop
  have hs : L.I.a ≤ L.I.from' back ∧ L.I.from' back ≤ L.I.b := by
    unfold Step.from'
    split_ifs
    exacts [⟨hab, le_rfl⟩, ⟨le_rfl, hab⟩]
  have hKlog := mks_K_le N h3
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = mks_K N := ⟨_, rfl⟩
  rw [← hK] at hKlog
  have hfE : ∀ w : Phase, RepulsiveChaos.markLaw F.E.f (L.I.from' back)
      {w' | mks_E F (L.I.from' back) L.I.a L.I.b L.I.h L.I.d um K w w'} ≤
        ENNReal.ofReal (Ce * K * (L.I.h * um ^ 4 * L.I.d ^ 2)) := fun w =>
    hfe F N _ _ _ _ _ _ K w (by omega) hS haθ hbθ hL.len hh0 hhτ hCh hd0 hu0
  have hπ : Ce * K * (L.I.h * um ^ 4 * L.I.d ^ 2) ≤ (N : ℝ) ^ (-1 - (1 / 5 : ℝ)) := by
    have h1 : Ce * K ≤ (N : ℝ) ^ ((1 : ℝ) / 20) := by
      refine le_trans ?_ (hlogK N (by omega))
      rw [pow_one]
      exact (mul_le_mul_of_nonneg_left hKlog hCe.le).trans (le_of_eq (by ring))
    have h2 : L.I.h * um ^ 4 * L.I.d ^ 2 = (N : ℝ) ^ ((-1253133 : ℝ) * eta) := by
      rw [hhI, hum', hdI]; unfold powScale
      rw [← Real.rpow_natCast ((N : ℝ) ^ _) 4, ← Real.rpow_natCast ((N : ℝ) ^ _) 2,
        ← Real.rpow_mul hN0.le, ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
      congr 1; push_cast; ring
    rw [h2]
    refine (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hN0.le _)).trans ?_
    rw [← Real.rpow_add hN0]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [eta])
  obtain ⟨p, hp⟩ : ∃ p : ℝ → Phase → Phase → Prop, p = mks_p F N (L.I.from' back) := ⟨_, rfl⟩
  obtain ⟨qm, hqm⟩ : ∃ qm : Phase → Phase → Prop, qm = mks_qm F N (L.I.from' back) t₁ L.h' := ⟨_, rfl⟩
  have hI : Icc L.I.a L.I.b ⊆ paddedWindow F.E.T pad := fun t ht => by
    have hp := hS.env.data.pad_pos
    exact ⟨by linarith [hS.ok.start, haθ.1, ht.1], by linarith [hS.ok.stop, ht.2]⟩
  have hJ1 : Icc F.α F.θ ⊆ paddedWindow F.E.T pad := fun t ht => by
    have hp := hS.env.data.pad_pos
    exact ⟨by linarith [hS.ok.start, ht.1], by linarith [hS.ok.stop, ht.2]⟩
  have hJ2 : Icc t₁ (t₁ + 8 * L.h') ⊆ paddedWindow F.E.T pad := fun t ht => by
    have hp := hS.env.data.pad_pos
    exact ⟨by linarith [hS.ok.start, ht.1], by linarith [hS.ok.order, hS.ok.stop, ht.2]⟩
  have hpm : ∀ V, MeasurableSet {x : Phase × Phase | p V x.1 x.2} := fun V =>
    hp ▸ mks_pm hS.env.flow hsp N V hJ1
  have hqmm : MeasurableSet {x : Phase × Phase | qm x.1 x.2} := hqm ▸ mks_qmm hS.env.flow hsp N t₁ L.h' hJ2
  -- fibres of the pair events
  have hτα : F.θ ≤ F.α + scTau N := by linarith [hS.ok.length]
  have hpf : ∀ (V U : ℝ) (x : Phase), 0 < U → 20 * scRf N ≤ scTau N * U →
      (‖x.2‖ ≤ logScale N ^ 2 → ∀ y : Phase, ‖y.2‖ ≤ logScale N ^ 2 → ‖x.2 - y.2‖ ≤ V →
        2 * (‖x.2 - y.2‖ + Cf * scTau N * (20 * scRf N)) ≤ U) →
      RepulsiveChaos.markLaw F.E.f (L.I.from' back) {y | p V x y} ≤
        ENNReal.ofReal (Cp * scTau N * (20 * scRf N) ^ 2 * (U * min 1 (U ^ 3))) := by
    intro V U x hU hrU hsp2
    by_cases hx : ‖x.2‖ ≤ logScale N ^ 2
    swap
    · have : {y | p V x y} = ∅ := by rw [hp]; ext y; simp [mks_p, hx]
      rw [this]; simp
    have h1 := hfp F N (L.I.from' back) F.α (F.α + scTau N) (20 * scRf N) U x (by omega) hS le_rfl
      (by linarith) le_rfl (by positivity) hU (by rwa [add_sub_cancel_left])
    rw [add_sub_cancel_left] at h1
    refine (measure_mono fun y hy => ?_).trans h1
    rw [hp] at hy
    obtain ⟨-, hy2, hxy, t, ht, hv⟩ := hy
    have htI : t ∈ Icc F.α (F.α + scTau N) := ⟨ht.1, ht.2.trans hτα⟩
    refine ⟨t, htI, hv, ?_⟩
    have hCτ2 : Cf * scTau N ^ 2 ≤ 1 / 2 := by
      have h1 : scTau N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eta])
      have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hCf.le hτ.le)
      nlinarith
    exact (tasm_rel_vel _ P Bs T pad Cf cf hS x y t _ htI hτpad hτ.le hCτ2 hv).trans (hsp2 hx y hy2 hxy)
  have hqf : ∀ x : Phase, RepulsiveChaos.markLaw F.E.f (L.I.from' back) {z | qm x z} ≤
      ENNReal.ofReal (Cp * (8 * L.h') * (5 * scRf N) ^ 2 * (5 * logScale N ^ 2)) := by
    intro x
    by_cases hx : ‖x.2‖ ≤ logScale N ^ 2
    swap
    · have : {z | qm x z} = ∅ := by rw [hqm]; ext y; simp [mks_qm, hx]
      rw [this]; simp
    have hrU : 5 * scRf N ≤ (t₁ + 8 * L.h' - t₁) * (5 * logScale N ^ 2) := by
      rw [add_sub_cancel_left]
      have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 5 * logScale N ^ 2 by linarith)
        (show (0 : ℝ) ≤ 8 * L.h' by linarith)
      linarith
    have h1 := hfp F N (L.I.from' back) t₁ (t₁ + 8 * L.h') (5 * scRf N) (5 * logScale N ^ 2) x (by omega) hS ht1
      (by linarith) ht2 (by positivity) (by positivity) hrU
    rw [add_sub_cancel_left] at h1
    refine (measure_mono fun z hz => ?_).trans (h1.trans (ENNReal.ofReal_le_ofReal ?_))
    swap
    · refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) (min_le_left _ _)) ?_
      exact mul_nonneg (mul_nonneg hCp.le (by linarith)) (sq_nonneg _)
    rw [hqm] at hz
    obtain ⟨-, hz2, t, ht, hv⟩ := hz
    have htI : t ∈ Icc F.α (F.α + scTau N) := ⟨ht1.trans ht.1, ht.2.trans ht2⟩
    refine ⟨t, ht, hv, ?_⟩
    have hCτ2 : Cf * scTau N ^ 2 ≤ 1 / 2 := by
      have h1 : scTau N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eta])
      have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hCf.le hτ.le)
      nlinarith
    refine (tasm_rel_vel _ P Bs T pad Cf cf hS x z t _ htI hτpad hτ.le hCτ2 hv).trans ?_
    have h2 := norm_sub_le x.2 z.2
    have h3 : Cf * scTau N * (5 * scRf N) ≤ 1 / 4 := by
      have := mul_le_mul hCτ (show 5 * scRf N ≤ 1 by linarith) (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 4)
      linarith
    linarith
  -- the pair mass, without and with the velocity restriction
  have hpf0 : ∀ x : Phase, RepulsiveChaos.markLaw F.E.f (L.I.from' back) {y | p (2 * logScale N ^ 2) x y} ≤
      ENNReal.ofReal (Cp * scTau N * (20 * scRf N) ^ 2 * (5 * logScale N ^ 2)) := by
    intro x
    refine (hpf _ (5 * logScale N ^ 2) x (by positivity) ?_ fun _ y _ h => ?_).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (by positivity) (min_le_left _ _))
        (mul_nonneg (mul_nonneg hCp.le hτ.le) (sq_nonneg _))))
    · have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 5 * logScale N ^ 2 by linarith) hτ.le
      linarith [hR80τ, hR]
    · have h3 : Cf * scTau N * (20 * scRf N) ≤ 1 / 4 := by
        have := mul_le_mul hCτ (show 20 * scRf N ≤ 1 by linarith) (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 4)
        linarith
      linarith
  have hpf1 : ∀ x : Phase, RepulsiveChaos.markLaw F.E.f (L.I.from' back) {y | p (2 * um) x y} ≤
      ENNReal.ofReal (Cp * scTau N * (20 * scRf N) ^ 2 * (625 * um ^ 4)) := by
    intro x
    refine (hpf _ (5 * um) x (by positivity) ?_ fun _ y _ h => ?_).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg hCp.le hτ.le) (sq_nonneg _))))
    · have := mul_nonneg hτ.le hu0.le
      linarith
    · have h3 : Cf * scTau N * (20 * scRf N) ≤ um / 4 := by
        have := mul_le_mul hCu (show 20 * scRf N ≤ 1 / 4 by linarith) (by positivity) hu0.le
        linarith
      linarith
    · have := mul_le_mul_of_nonneg_left (min_le_right (1 : ℝ) ((5 * um) ^ 3)) (show 0 ≤ 5 * um by positivity)
      exact this.trans (le_of_eq (by ring))
  have hmix : ∀ x y : Phase, ‖x.2‖ ≤ logScale N ^ 2 → RepulsiveChaos.markLaw F.E.f (L.I.from' back)
      {z | qm x z ∧ ‖y.2 - z.2‖ ≤ 2 * um} ≤ ENNReal.ofReal (Cm * logScale N ^ 2 * L.h' * scRf N ^ 2 * um ^ 3) := by
    intro x y hx
    refine (measure_mono fun z hz => ?_).trans
      (hfm F N (L.I.from' back) L.h' t₁ um x y (by omega) hS hRh ht1 ht2 hRτ1 hCu hCτ hx)
    obtain ⟨hz1, hz2⟩ := hz
    rw [hqm] at hz1
    exact ⟨hz1.2.1, hz2, hz1.2.2⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = scTau N * scRf N ^ 2 * L.h' * scRf N ^ 2 := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by
    rw [hX]
    exact mul_nonneg (mul_nonneg (mul_nonneg hτ.le (sq_nonneg _)) hh'0.le) (sq_nonneg _)
  have hmass1 : ∀ e : Fin 3, (Measure.pi fun _ : Fin 3 => RepulsiveChaos.markLaw F.E.f (L.I.from' back))
      {w | p (if e = 0 then 2 * um else 2 * logScale N ^ 2) (w 0) (w 1) ∧ (qm (w 0) (w 2) ∧
        (e = 0 ∨ ‖(w (if e = 1 then 0 else 1)).2 - (w 2).2‖ ≤ 2 * um))} ≤
      ENNReal.ofReal (A * (logScale N ^ 4 * X * um ^ 3)) := by
    intro e
    have hu34 : um ^ 4 ≤ um ^ 3 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
    have key : ∀ (c : ℝ) (k : ℕ) (u' : ℝ), 0 ≤ c → c ≤ A → k ≤ 4 → 0 ≤ u' → u' ≤ um ^ 3 →
        c * (logScale N ^ k * X * u') ≤ A * (logScale N ^ 4 * X * um ^ 3) := by
      intro c k u' hc hcA hk hu' hu
      have h1 : logScale N ^ k * X * u' ≤ logScale N ^ 4 * X * um ^ 3 :=
        mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 hk) hX0) hu hu' (mul_nonneg (pow_nonneg hL0 _) hX0)
      exact (mul_le_mul_of_nonneg_left h1 hc).trans
        (mul_le_mul_of_nonneg_right hcA (mul_nonneg (mul_nonneg (pow_nonneg hL0 _) hX0) (pow_nonneg hu0.le _)))
    have hbig : 400 * 625 * 8 * 25 * 5 * Cp ^ 2 ≤ A ∧ 400 * 5 * Cp * Cm ≤ A := by
      have h1 : 0 ≤ 400 * 625 * 8 * 25 * 5 * Cp ^ 2 := by positivity
      have h2 : 0 ≤ 400 * 5 * Cp * Cm := by positivity
      rw [hA]; constructor <;> linarith
    by_cases he : e = 0
    · simp only [he, if_true, true_or, and_true]
      refine (mkt_fubini_three _ (p (2 * um)) qm _ _ (hpm _) hqmm hpf1 hqf).trans ?_
      rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg hCp.le hτ.le) (sq_nonneg _))
        (mul_nonneg (by norm_num) (pow_nonneg hu0.le _)))]
      refine ENNReal.ofReal_le_ofReal ?_
      have e1 : Cp * scTau N * (20 * scRf N) ^ 2 * (625 * um ^ 4) *
          (Cp * (8 * L.h') * (5 * scRf N) ^ 2 * (5 * logScale N ^ 2)) =
          (400 * 625 * 8 * 25 * 5 * Cp ^ 2) * (logScale N ^ 2 * X * um ^ 4) := by rw [hX]; ring
      rw [e1]
      exact key _ 2 _ (by positivity) hbig.1 (by norm_num) (pow_nonneg hu0.le _) hu34
    · simp only [he, if_false, false_or]
      have hq3m : MeasurableSet {w : Fin 3 → Phase |
          p (2 * logScale N ^ 2) (w 0) (w 1) ∧ (qm (w 0) (w 2) ∧
            ‖(w (if e = 1 then 0 else 1)).2 - (w 2).2‖ ≤ 2 * um)} :=
        (mks_hwm 0 1 _ (hpm _)).inter ((mks_hwm 0 2 qm hqmm).inter (mks_hvm _ _ _))
      have hdep : (Measure.pi fun _ : Fin 3 => RepulsiveChaos.markLaw F.E.f (L.I.from' back))
          {w | p (2 * logScale N ^ 2) (w 0) (w 1) ∧ (qm (w 0) (w 2) ∧
            ‖(w (if e = 1 then 0 else 1)).2 - (w 2).2‖ ≤ 2 * um)} ≤
          ENNReal.ofReal (Cp * scTau N * (20 * scRf N) ^ 2 * (5 * logScale N ^ 2)) *
            ENNReal.ofReal (Cm * logScale N ^ 2 * L.h' * scRf N ^ 2 * um ^ 3) := by
        have hx2 : ∀ x y : Phase, p (2 * logScale N ^ 2) x y → ‖x.2‖ ≤ logScale N ^ 2 := fun x y h => by
          rw [hp] at h; exact h.1
        by_cases he1 : e = 1
        · simp only [he1, if_true]
          simp only [he1, if_true] at hq3m
          exact mkt_fubini_dep _ (p (2 * logScale N ^ 2)) (fun x _ z => qm x z ∧ ‖x.2 - z.2‖ ≤ 2 * um) _ _
            hq3m (hpm _) hpf0 (fun x y h => hmix x x (hx2 x y h))
        · simp only [he1, if_false]
          simp only [he1, if_false] at hq3m
          exact mkt_fubini_dep _ (p (2 * logScale N ^ 2)) (fun x y z => qm x z ∧ ‖y.2 - z.2‖ ≤ 2 * um) _ _
            hq3m (hpm _) hpf0 (fun x y h => hmix x y (hx2 x y h))
      refine hdep.trans ?_
      rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg hCp.le hτ.le) (sq_nonneg _))
        (by positivity))]
      refine ENNReal.ofReal_le_ofReal ?_
      have e1 : Cp * scTau N * (20 * scRf N) ^ 2 * (5 * logScale N ^ 2) *
          (Cm * logScale N ^ 2 * L.h' * scRf N ^ 2 * um ^ 3) =
          (400 * 5 * Cp * Cm) * (logScale N ^ 4 * X * um ^ 3) := by rw [hX]; ring
      rw [e1]
      exact key _ 4 _ (by positivity) hbig.2 le_rfl (pow_nonneg hu0.le _) le_rfl
  have hmass2 : ∀ e : Fin 2, (Measure.pi fun _ : Fin 4 => RepulsiveChaos.markLaw F.E.f (L.I.from' back))
      {w | p (2 * logScale N ^ 2) (w 0) (w 1) ∧ qm (w 0) (w 2) ∧
        mks_E F (L.I.from' back) L.I.a L.I.b L.I.h L.I.d um K (w (if e = 0 then 0 else 2)) (w 3)} ≤
      ENNReal.ofReal (A' * (logScale N ^ 5 * X * (L.I.h * um ^ 4 * L.I.d ^ 2))) := by
    intro e
    have hc : (if e = 0 then (0 : Fin 4) else 2) = 0 ∨ (if e = 0 then (0 : Fin 4) else 2) = 2 := by
      split_ifs
      exacts [Or.inl rfl, Or.inr rfl]
    have hrm : MeasurableSet {x : Phase × Phase |
        mks_E F (L.I.from' back) L.I.a L.I.b L.I.h L.I.d um K x.1 x.2} :=
      mks_E_meas hS.env.flow hsp _ _ _ _ _ _ hI
    refine (mkt_fubini_four _ (p (2 * logScale N ^ 2)) qm
      (mks_E F (L.I.from' back) L.I.a L.I.b L.I.h L.I.d um K) _ _ _ (hpm _) hqmm hrm hpf0 hqf hfE _ hc).trans ?_
    have h0 : 0 ≤ Cp * scTau N * (20 * scRf N) ^ 2 * (5 * logScale N ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg hCp.le hτ.le) (sq_nonneg _)) (by positivity)
    have h1 : 0 ≤ Cp * (8 * L.h') * (5 * scRf N) ^ 2 * (5 * logScale N ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg hCp.le (by linarith)) (sq_nonneg _)) (by positivity)
    rw [← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul (mul_nonneg h0 h1)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hY : 0 ≤ L.I.h * um ^ 4 * L.I.d ^ 2 :=
      mul_nonneg (mul_nonneg hh0.le (pow_nonneg hu0.le _)) (sq_nonneg _)
    obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = 400 * 5 * 8 * 25 * 5 * Cp ^ 2 * Ce := ⟨_, rfl⟩
    have hc00 : 0 ≤ c0 := by rw [hc0]; positivity
    have e1 : Cp * scTau N * (20 * scRf N) ^ 2 * (5 * logScale N ^ 2) *
        (Cp * (8 * L.h') * (5 * scRf N) ^ 2 * (5 * logScale N ^ 2)) *
          (Ce * K * (L.I.h * um ^ 4 * L.I.d ^ 2)) =
        (c0 * logScale N ^ 4 * X * (L.I.h * um ^ 4 * L.I.d ^ 2)) * K := by rw [hc0, hX]; ring
    have e2 : A' * (logScale N ^ 5 * X * (L.I.h * um ^ 4 * L.I.d ^ 2)) =
        (c0 * logScale N ^ 4 * X * (L.I.h * um ^ 4 * L.I.d ^ 2)) * (4 * logScale N) := by
      rw [hA', hc0]; ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hKlog
      (mul_nonneg (mul_nonneg (mul_nonneg hc00 (pow_nonneg hL0 _)) hX0) hY)
  subst hum
  refine ⟨fun w => ?_, fun e => ?_, fun e => ?_⟩
  · rw [← hK]
    exact (hfE w).trans (ENNReal.ofReal_le_ofReal hπ)
  · have h := hmass1 e
    rw [hp, hqm, hX] at h
    exact h
  · have h := hmass2 e
    rw [hp, hqm, hX, hK] at h
    exact h

end ChaosF.Proofs
