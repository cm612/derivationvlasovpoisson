module

public import ChaosF.Section3.Proofs.RfFam
public import ChaosF.Section3.Proofs.CpCap

/-! # Part F, Section 3: the tubes of one slab (FILE RfSlabA, prefix `rf_sl_`)

`rf_sl_fam` is the generic construction: floor boxes of size `(a w, w)` at the time `σ`, one straight tube per box, weighted by the
largest box impulse over the primary labels.  The bound of the total weight by `capacity` is in RfSlab. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 S3.Entries MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

/-- The floor box of the phase point `(x, v)`, transported back by `s`. -/
def rf_sl_box (a w s : ℝ) (e : cp_Lat) (x v : Pos) : Prop :=
  ∀ c : Fin 3, ⌊(x c - s * v c) / (a * w)⌋ = e.1 c ∧ ⌊v c / w⌋ = e.2 c

/-- The impulse to `j` from the current particles of the box `e`. -/
noncomputable def rf_sl_g (D : Block N) (H : Entries N) (U w a σ : ℝ) (e : cp_Lat) (j : Fin N) (u : ℝ) : ℝ :=
  ∑ i ∈ (H.cur D u).filter (fun i => D.r u i j ≤ D.bj j ∧ U / 2 ≤ ‖(D.γ u i).2 - (D.bar u j).2‖ ∧
    ‖(D.γ u i).2 - (D.bar u j).2‖ ≤ 2 * U ∧ rf_sl_box a w (u - σ) e (D.γ u i).1 (D.γ u i).2), D.F u i j

noncomputable def rf_sl_om (D : Block N) (H : Entries N) (U w a σ τ2 : ℝ) (e : cp_Lat) (j : Fin N) : ℝ :=
  ∫ u in σ..(min τ2 (max σ (H.entry D j))), rf_sl_g D H U w a σ e j u

lemma rf_sl_F_nonneg (D : Block N) (u : ℝ) (i j : Fin N) : 0 ≤ D.F u i j := by
  unfold Block.F Sparse.pairF
  refine mul_nonneg ?_ (norm_nonneg _)
  change 0 ≤ (N : ℝ)⁻¹
  positivity

lemma rf_sl_g_nonneg (D : Block N) (H : Entries N) (U w a σ : ℝ) (e : cp_Lat) (j : Fin N) (u : ℝ) :
    0 ≤ rf_sl_g D H U w a σ e j u := Finset.sum_nonneg fun i _ => rf_sl_F_nonneg D u i j

/-- Integrability of a filtered impulse. -/
lemma rf_sl_int (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N) (j : Fin N)
    (S : Fin N → ℝ → Prop) (hS : ∀ i, MeasurableSet (Icc 0 D.tf ∩ {u | S i u})) :
    IntegrableOn (fun u => ∑ i ∈ (H.cur D u).filter (fun i => S i u), D.F u i j) (Icc 0 D.tf) := by
  have e : (fun u => ∑ i ∈ (H.cur D u).filter (fun i => S i u), D.F u i j) =
      fun u => ∑ i : Fin N, if i ∈ H.cur D u ∧ S i u then D.F u i j else 0 := by
    funext u
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    simp
  rw [e]
  refine integrable_finsetSum _ fun i _ => ?_
  have hI : IntegrableOn (fun u => D.F u i j) (Icc 0 D.tf) volume :=
    ContinuousOn.integrableOn_Icc (phys_F D hD hN i j)
  refine (hI.indicator ((mem_cur_meas D H i).inter (hS i))).congr_fun ?_ measurableSet_Icc
  intro u hu
  by_cases h : i ∈ H.cur D u ∧ S i u
  · rw [Set.indicator_of_mem (show u ∈ {u | i ∈ H.cur D u} ∩ (Icc 0 D.tf ∩ {u | S i u}) from ⟨h.1, hu, h.2⟩)]
    exact (ite_eq_left h).symm
  · rw [Set.indicator_of_notMem (s := {u | i ∈ H.cur D u} ∩ (Icc 0 D.tf ∩ {u | S i u})) (fun h' => h ⟨h'.1, h'.2.2⟩)]
    exact (ite_eq_right h).symm

lemma rf_sl_floor_meas {I : Set ℝ} (hI : IsClosed I) {h : ℝ → ℝ} (hh : ContinuousOn h I) (n : ℤ) :
    MeasurableSet (I ∩ {u | ⌊h u⌋ = n}) := by
  have h1 := (hh.preimage_isClosed_of_isClosed hI (isClosed_Ici (a := (n : ℝ)))).measurableSet
  have h2 := (hh.preimage_isClosed_of_isClosed hI (isClosed_Ici (a := (n : ℝ) + 1))).measurableSet
  refine (h1.diff h2).congr ?_
  ext u
  have e : ⌊h u⌋ = n ↔ (n : ℝ) ≤ h u ∧ ¬ ((n : ℝ) + 1 ≤ h u) := by rw [Int.floor_eq_iff, not_le]
  show (u ∈ I ∧ (n : ℝ) ≤ h u) ∧ ¬ (u ∈ I ∧ (n : ℝ) + 1 ≤ h u) ↔ u ∈ I ∧ ⌊h u⌋ = n
  rw [e]
  tauto

lemma rf_sl_g_int (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (hpad : D.tf < pad) (H : Entries N)
    (U w a σ : ℝ) (e : cp_Lat) (j : Fin N) : IntegrableOn (rf_sl_g D H U w a σ e j) (Icc 0 D.tf) := by
  suffices key : ∀ i, MeasurableSet (Icc 0 D.tf ∩ {u | D.r u i j ≤ D.bj j ∧ U / 2 ≤ ‖(D.γ u i).2 - (D.bar u j).2‖ ∧
      ‖(D.γ u i).2 - (D.bar u j).2‖ ≤ 2 * U ∧ rf_sl_box a w (u - σ) e (D.γ u i).1 (D.γ u i).2}) by
    have h := rf_sl_int D hD hN H j _ key
    refine h.congr_fun (fun u _ => ?_) measurableSet_Icc
    unfold rf_sl_g
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [Finset.mem_filter]
  intro i
  have hbar : ContinuousOn (fun u => (D.bar u j).2) (Icc 0 D.tf) := fun u hu =>
    (mx_bar_snd_hasDeriv D hD hpad j hu).continuousAt.continuousWithinAt
  have hr : ContinuousOn (fun u => D.r u i j) (Icc 0 D.tf) := ((phys_gamma D hD i).sub (phys_gamma D hD j)).norm
  have hw : ContinuousOn (fun u => ‖(D.γ u i).2 - (D.bar u j).2‖) (Icc 0 D.tf) := ((phys_vel D hD i).sub hbar).norm
  have h1 := (hr.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := D.bj j))).measurableSet
  have h2 := (hw.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := U / 2))).measurableSet
  have h3 := (hw.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := 2 * U))).measurableSet
  have hx : ∀ c : Fin 3, ContinuousOn (fun u => ((D.γ u i).1 c - (u - σ) * (D.γ u i).2 c) / (a * w)) (Icc 0 D.tf) := by
    intro c
    have p := (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) c).comp_continuousOn (phys_gamma D hD i)
    have v := (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) c).comp_continuousOn (phys_vel D hD i)
    exact (p.sub ((continuousOn_id.sub continuousOn_const).mul v)).div_const _
  have hv : ∀ c : Fin 3, ContinuousOn (fun u => (D.γ u i).2 c / w) (Icc 0 D.tf) := fun c =>
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) c).comp_continuousOn (phys_vel D hD i)).div_const _
  have h4 := MeasurableSet.iInter fun c => rf_sl_floor_meas isClosed_Icc (hx c) (e.1 c)
  have h5 := MeasurableSet.iInter fun c => rf_sl_floor_meas isClosed_Icc (hv c) (e.2 c)
  refine ((h1.inter h2).inter (h3.inter (h4.inter h5))).congr ?_
  ext u
  simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ici, mem_iInter, mem_ofPred_eq, rf_sl_box]
  constructor
  · rintro ⟨⟨⟨hI, a1⟩, ⟨-, a2⟩⟩, ⟨-, a3⟩, a4, a5⟩
    exact ⟨hI, a1, a2, a3, fun c => ⟨(a4 c).2, (a5 c).2⟩⟩
  · rintro ⟨hI, a1, a2, a3, a4⟩
    exact ⟨⟨⟨hI, a1⟩, ⟨hI, a2⟩⟩, ⟨hI, a3⟩, fun c => ⟨hI, (a4 c).1⟩, fun c => ⟨hI, (a4 c).2⟩⟩

lemma rf_sl_g_ii (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (hpad : D.tf < pad) (H : Entries N)
    (U w a σ : ℝ) (e : cp_Lat) (j : Fin N) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ D.tf) :
    IntervalIntegrable (rf_sl_g D H U w a σ e j) volume x y := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hxy]
  exact (rf_sl_g_int D hD hN hpad H U w a σ e j).mono_set (Icc_subset_Icc hx hy)

/-- A positive box impulse has a witness before the entry. -/
lemma rf_sl_wit (D : Block N) (H : Entries N) (U w a σ τ2 : ℝ) (e : cp_Lat) (j : Fin N) (hστ : σ ≤ τ2)
    (h : 0 < rf_sl_om D H U w a σ τ2 e j) :
    ∃ u ∈ Icc σ τ2, u < H.entry D j ∧ rf_sl_g D H U w a σ e j u ≠ 0 := by
  by_contra hc
  have hσb : σ ≤ min τ2 (max σ (H.entry D j)) := le_min hστ (le_max_left _ _)
  have h0 : rf_sl_om D H U w a σ τ2 e j = 0 := by
    refine intervalIntegral.integral_zero_ae ?_
    have hcount : ({min τ2 (max σ (H.entry D j))} : Set ℝ).Countable := countable_singleton _
    filter_upwards [hcount.ae_notMem volume] with u hu huI
    rw [uIoc_of_le hσb] at huI
    have hlt : u < min τ2 (max σ (H.entry D j)) := lt_of_le_of_ne huI.2 hu
    have h2 : u < max σ (H.entry D j) := lt_of_lt_of_le hlt (min_le_right _ _)
    have h3 : u < H.entry D j := by
      rcases lt_max_iff.1 h2 with h4 | h4
      · exact absurd huI.1 (not_lt.2 h4.le)
      · exact h4
    by_contra h5
    exact hc ⟨u, ⟨huI.1.le, (hlt.trans_le (min_le_left _ _)).le⟩, h3, h5⟩
  rw [h0] at h
  exact lt_irrefl _ h

lemma rf_sl_coord (v : Pos) (c : Fin 3) : |v c| ≤ ‖v‖ := by
  simpa using PiLp.norm_apply_le v c

lemma rf_sl_norm3 (p : Pos) {r : ℝ} (hr : 0 ≤ r) (h : ∀ c : Fin 3, |p c| ≤ r) : ‖p‖ ≤ 2 * r := by
  have h2 : ‖p‖ ^ 2 ≤ (2 * r) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have k : ∀ c : Fin 3, ‖p c‖ ^ 2 ≤ r ^ 2 := fun c => by
      rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h c) 2
    nlinarith [k 0, k 1, k 2]
  exact (abs_le_of_sq_le_sq' h2 (by linarith)).2

/-- The centre of a box is close to its points. -/
lemma rf_sl_centre {a w s : ℝ} (ha : 0 < a) (hw : 0 < w) {e : cp_Lat} {x v : Pos} (h : rf_sl_box a w s e x v) :
    ‖(a * w) • (mx_pt e).1 - (x - s • v)‖ ≤ a * w ∧ ‖w • (mx_pt e).2 - v‖ ≤ w := by
  have haw : 0 < a * w := mul_pos ha hw
  have hm1 : ∀ c : Fin 3, (mx_pt e).1 c = (e.1 c : ℝ) + 1 / 2 := fun c => by simp [mx_pt, mx_lat]
  have hm2 : ∀ c : Fin 3, (mx_pt e).2 c = (e.2 c : ℝ) + 1 / 2 := fun c => by simp [mx_pt, mx_lat]
  have key : ∀ (b y : ℝ) (n : ℤ), 0 < b → ⌊y / b⌋ = n → |b * ((n : ℝ) + 1 / 2) - y| ≤ b / 2 := by
    intro b y n hb hn
    have h1 := cp_cap_floor_bound _ _ hn
    have e : b * ((n : ℝ) + 1 / 2) - y = -(b * (y / b - ((n : ℝ) + 1 / 2))) := by field_simp; ring
    rw [e, abs_neg, abs_mul, abs_of_pos hb]
    nlinarith [mul_le_mul_of_nonneg_left h1 hb.le]
  constructor
  · have := rf_sl_norm3 ((a * w) • (mx_pt e).1 - (x - s • v)) (r := a * w / 2) (by positivity) (fun c => by
      have e1 : ((a * w) • (mx_pt e).1 - (x - s • v)) c = a * w * ((e.1 c : ℝ) + 1 / 2) - (x c - s * v c) := by
        simp [hm1]
      rw [e1]
      exact key _ _ _ haw (h c).1)
    linarith
  · have := rf_sl_norm3 (w • (mx_pt e).2 - v) (r := w / 2) (by positivity) (fun c => by
      have e1 : (w • (mx_pt e).2 - v) c = w * ((e.2 c : ℝ) + 1 / 2) - v c := by simp [hm2]
      rw [e1]
      exact key _ _ _ hw (h c).2)
    linarith

/-- **The family of one slab.** -/
lemma rf_sl_fam (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (hpad : D.tf < pad) (hN3 : (3 : ℝ) ≤ N)
    (H : Entries N) {t : ℝ} (htf : t ≤ D.tf) (ht1 : t ≤ 1)
    (hγ : ∀ i, ∀ s ∈ Icc 0 t, ‖D.γ s i‖ ≤ (N : ℝ) ^ 3) {δx : ℝ} (hδx : 0 ≤ δx)
    (hpos : ∀ u ∈ Icc 0 t, ∀ j, D.kind j = .primary → u ≤ H.entry D j → ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ δx)
    (U w a σ τ2 K' len W' : ℝ) (hw : 0 < w) (hw1 : w ≤ 1) (hwU : w ≤ U) (ha : 0 < a) (ha1 : a ≤ 1)
    (hσ : 0 ≤ σ) (hστ : σ ≤ τ2) (hτt : τ2 ≤ t) (haτ : τ2 - σ ≤ a) (halen : a ≤ len)
    (h3H : σ + len ≤ 3 * sc eH N) (hW' : 2 * a * w + sc eb N + δx ≤ W') (hK' : 3 ≤ K') :
    ∃ (𝒞 : Finset cp_Lat) (j : cp_Lat → Fin N), (∀ e ∈ 𝒞, D.kind (j e) = .primary) ∧
      (∀ e ∈ 𝒞, 0 < rf_sl_om D H U w a σ τ2 e (j e)) ∧
      rf_Fam D H K' U len W' ((N : ℝ) ^ 6) (∑ e ∈ 𝒞, rf_sl_om D H U w a σ τ2 e (j e)) σ τ2 := by
  have haw : 0 < a * w := mul_pos ha hw
  have hx3 : (0 : ℝ) ≤ (N : ℝ) ^ 3 := by positivity
  -- a finite set containing all the boxes met
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = ⌈(2 * (N : ℝ) ^ 3) / (a * w) + (N : ℝ) ^ 3 / w⌉ + 1 := ⟨_, rfl⟩
  obtain ⟨Big, hBig⟩ : ∃ Big : Finset cp_Lat, Big =
      (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-M) M) ×ˢ (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-M) M) :=
    ⟨_, rfl⟩
  obtain ⟨bx, hbx⟩ : ∃ bx : Fin N → ℝ → cp_Lat, ∀ i u, bx i u =
      (fun c => ⌊((D.γ u i).1 c - (u - σ) * (D.γ u i).2 c) / (a * w)⌋, fun c => ⌊(D.γ u i).2 c / w⌋) :=
    ⟨_, fun _ _ => rfl⟩
  have hbox_iff : ∀ i u e, rf_sl_box a w (u - σ) e (D.γ u i).1 (D.γ u i).2 ↔ bx i u = e := by
    intro i u e
    rw [hbx, Prod.ext_iff]
    exact ⟨fun h => ⟨funext fun c => (h c).1, funext fun c => (h c).2⟩, fun h c => ⟨congrFun h.1 c, congrFun h.2 c⟩⟩
  have hpv : ∀ i, ∀ u ∈ Icc σ τ2, ‖(D.γ u i).1‖ ≤ (N : ℝ) ^ 3 ∧ ‖(D.γ u i).2‖ ≤ (N : ℝ) ^ 3 ∧
      ‖(D.γ u i).1 - (u - σ) • (D.γ u i).2‖ ≤ 2 * (N : ℝ) ^ 3 := by
    intro i u hu
    have hu' : u ∈ Icc 0 t := ⟨hσ.trans hu.1, hu.2.trans hτt⟩
    have h1 := (norm_fst_le _).trans (hγ i u hu')
    have h2 := (norm_snd_le _).trans (hγ i u hu')
    refine ⟨h1, h2, ?_⟩
    have hs : |u - σ| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hu.1, hu'.2]
    have h3 : ‖(u - σ) • (D.γ u i).2‖ ≤ 1 * (N : ℝ) ^ 3 := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hs h2 (norm_nonneg _) zero_le_one
    linarith [norm_sub_le (D.γ u i).1 ((u - σ) • (D.γ u i).2)]
  have hmaps : ∀ i, ∀ u ∈ Icc σ τ2, bx i u ∈ Big := by
    intro i u hu
    obtain ⟨-, h2, h3⟩ := hpv i u hu
    have key : ∀ y : ℝ, |y| ≤ (2 * (N : ℝ) ^ 3) / (a * w) + (N : ℝ) ^ 3 / w → ⌊y⌋ ∈ Finset.Icc (-M) M := by
      intro y hy
      rw [abs_le] at hy
      have hc := Int.le_ceil ((2 * (N : ℝ) ^ 3) / (a * w) + (N : ℝ) ^ 3 / w)
      have hM' : (M : ℝ) = (⌈(2 * (N : ℝ) ^ 3) / (a * w) + (N : ℝ) ^ 3 / w⌉ : ℝ) + 1 := by
        rw [hM]; push_cast; ring
      rw [Finset.mem_Icc]
      constructor
      · rw [Int.le_floor]; push_cast; linarith [hy.1]
      · have : (⌊y⌋ : ℝ) ≤ (M : ℝ) := (Int.floor_le y).trans (by linarith [hy.2])
        exact_mod_cast this
    have n1 : 0 ≤ (2 * (N : ℝ) ^ 3) / (a * w) := by positivity
    have n2 : 0 ≤ (N : ℝ) ^ 3 / w := by positivity
    rw [hBig, Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset, hbx]
    refine ⟨fun c => key _ ?_, fun c => key _ ?_⟩
    · have e : (D.γ u i).1 c - (u - σ) * (D.γ u i).2 c = ((D.γ u i).1 - (u - σ) • (D.γ u i).2) c := by simp
      rw [e, abs_div, abs_of_pos haw]
      have := div_le_div_of_nonneg_right ((rf_sl_coord _ c).trans h3) haw.le
      linarith
    · rw [abs_div, abs_of_pos hw]
      have := div_le_div_of_nonneg_right ((rf_sl_coord _ c).trans h2) hw.le
      linarith
  -- the boxes of positive weight and their sources
  obtain ⟨P, hPdef⟩ : ∃ P : Finset (Fin N), P = Finset.univ.filter (fun j => D.kind j = .primary) := ⟨_, rfl⟩
  have hP : ∀ j, j ∈ P ↔ D.kind j = .primary := fun j => by rw [hPdef]; simp
  obtain ⟨𝒞, h𝒞⟩ : ∃ 𝒞 : Finset cp_Lat, 𝒞 = Big.filter (fun e => ∃ j ∈ P, 0 < rf_sl_om D H U w a σ τ2 e j) := ⟨_, rfl⟩
  rcases P.eq_empty_or_nonempty with hPe | hPne
  · refine ⟨∅, fun _ => ⟨0, by omega⟩, by simp, by simp, 0, Fin.elim0, Fin.elim0, fun e => e.elim0, by simp,
      fun j hj => ?_⟩
    have := (hP j).2 hj
    rw [hPe] at this; simp at this
  have hmax : ∀ e, ∃ j ∈ P, ∀ j' ∈ P, rf_sl_om D H U w a σ τ2 e j' ≤ rf_sl_om D H U w a σ τ2 e j := fun e =>
    Finset.exists_max_image P _ hPne
  choose jm hjm hjmax using hmax
  have h𝒞pos : ∀ e ∈ 𝒞, 0 < rf_sl_om D H U w a σ τ2 e (jm e) := by
    intro e he
    rw [h𝒞, Finset.mem_filter] at he
    obtain ⟨-, j, hj, h0⟩ := he
    exact h0.trans_le (hjmax e j hj)
  refine ⟨𝒞, jm, fun e _ => (hP _).1 (hjm e), h𝒞pos, ?_⟩
  -- the tubes
  have htube : ∀ e ∈ 𝒞, ∃ z : Phase, ‖z‖ ≤ (N : ℝ) ^ 6 ∧ z.2 = w • (mx_pt e).2 ∧
      z.1 + σ • z.2 = (a * w) • (mx_pt e).1 := by
    intro e he
    obtain ⟨u, hu, -, hg⟩ := rf_sl_wit D H U w a σ τ2 e (jm e) hστ (h𝒞pos e he)
    obtain ⟨i, hi, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
    rw [Finset.mem_filter] at hi
    have hb := hi.2.2.2.2
    obtain ⟨c1, c2⟩ := rf_sl_centre ha hw hb
    obtain ⟨-, h2, h3⟩ := hpv i u hu
    have n1 : ‖(a * w) • (mx_pt e).1‖ ≤ a * w + 2 * (N : ℝ) ^ 3 := by
      have := norm_le_norm_sub_add ((a * w) • (mx_pt e).1) ((D.γ u i).1 - (u - σ) • (D.γ u i).2)
      linarith
    have n2 : ‖w • (mx_pt e).2‖ ≤ w + (N : ℝ) ^ 3 := by
      have := norm_le_norm_sub_add (w • (mx_pt e).2) (D.γ u i).2
      linarith
    have haw1 : a * w ≤ 1 := by nlinarith
    have hσ1 : σ ≤ 1 := hστ.trans (hτt.trans ht1)
    have h27 : (27 : ℝ) ≤ (N : ℝ) ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) hN3 3
      norm_num at this; exact this
    have h66 : 10 * (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 6 := by
      have : (N : ℝ) ^ 6 = (N : ℝ) ^ 3 * (N : ℝ) ^ 3 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) hx3
    refine ⟨((a * w) • (mx_pt e).1 - σ • (w • (mx_pt e).2), w • (mx_pt e).2), ?_, rfl, by simp⟩
    rw [Prod.norm_def]
    refine max_le ?_ (by linarith)
    have n3 : ‖σ • (w • (mx_pt e).2)‖ ≤ w + (N : ℝ) ^ 3 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ]
      exact (mul_le_of_le_one_left (norm_nonneg _) hσ1).trans n2
    exact (norm_sub_le _ _).trans (by linarith)
  choose! z hz hz2 hz1 using htube
  obtain ⟨tube, htubed⟩ : ∃ tube : cp_Lat → VisitTest, ∀ e, tube e =
      ⟨fun u => ((z e).1 + u • (z e).2, (z e).2), σ, len, W', U⟩ := ⟨_, fun _ => rfl⟩
  have hω0 : ∀ e ∈ 𝒞, 0 ≤ rf_sl_om D H U w a σ τ2 e (jm e) := fun e he => (h𝒞pos e he).le
  have henum : ∀ k : Fin 𝒞.card, ((𝒞.equivFin.symm k : 𝒞) : cp_Lat) ∈ 𝒞 := fun k => (𝒞.equivFin.symm k).2
  refine ⟨𝒞.card, fun k => tube (𝒞.equivFin.symm k : 𝒞),
    fun k => rf_sl_om D H U w a σ τ2 (𝒞.equivFin.symm k : 𝒞) (jm (𝒞.equivFin.symm k : 𝒞)), ?_, ?_, ?_⟩
  · intro k
    have he := henum k
    refine ⟨hω0 _ he, ⟨z (𝒞.equivFin.symm k : 𝒞), hz _ he, ?_⟩, ?_⟩
    · simp only [htubed]
    · simp only [htubed]
      exact ⟨hσ, h3H, trivial, trivial, trivial⟩
  · refine le_of_eq ?_
    rw [← Finset.sum_coe_sort 𝒞 (fun e => rf_sl_om D H U w a σ τ2 e (jm e))]
    exact Equiv.sum_comp 𝒞.equivFin.symm (fun e : 𝒞 => rf_sl_om D H U w a σ τ2 e (jm e))
  intro j hj t₁ ht₁ t₂ ht₂ hte
  have hjP := (hP j).2 hj
  obtain ⟨Q, hQ⟩ : ∃ Q : cp_Lat → Prop, ∀ e, Q e = ∃ u ∈ Icc t₁ t₂, (tube e).Hit D.φ D.t₀ K' u (D.γ 0 j) :=
    ⟨_, fun _ => rfl⟩
  have hreindex : ∑ k ∈ Finset.univ.filter (fun k : Fin 𝒞.card => Q (𝒞.equivFin.symm k : 𝒞)),
      rf_sl_om D H U w a σ τ2 (𝒞.equivFin.symm k : 𝒞) (jm (𝒞.equivFin.symm k : 𝒞)) =
      ∑ e ∈ 𝒞.filter Q, rf_sl_om D H U w a σ τ2 e (jm e) := by
    rw [Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_coe_sort 𝒞 (fun e => if Q e then rf_sl_om D H U w a σ τ2 e (jm e) else 0)]
    exact Equiv.sum_comp 𝒞.equivFin.symm (fun e : 𝒞 => if Q e then rf_sl_om D H U w a σ τ2 e (jm e) else 0)
  have hgoal : H.shellImpulse D U t₁ t₂ j ≤ ∑ e ∈ 𝒞.filter Q, rf_sl_om D H U w a σ τ2 e (jm e) := by
    have h0t1 : 0 ≤ t₁ := hσ.trans ht₁.1
    have h2tf : t₂ ≤ D.tf := ht₂.2.trans (hτt.trans htf)
    have hsub : Icc t₁ t₂ ⊆ Icc σ τ2 := Icc_subset_Icc ht₁.1 ht₂.2
    -- decomposition into the boxes
    have hdec : H.shellImpulse D U t₁ t₂ j = ∑ e ∈ Big, ∫ u in t₁..t₂, rf_sl_g D H U w a σ e j u := by
      unfold Entries.shellImpulse
      rw [← intervalIntegral.integral_finsetSum
        (fun e _ => rf_sl_g_ii D hD hN hpad H U w a σ e j h0t1 ht₂.1 h2tf)]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le ht₂.1] at hu
      have hu' := hsub hu
      simp only [rf_sl_g]
      symm
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun i => bx i u) (t := Big) (fun i _ => hmaps i u hu')]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr ?_ fun _ _ => rfl
      ext i
      simp only [Finset.mem_filter, hbox_iff]
      tauto
    rw [hdec]
    have hI0 : ∀ e, 0 ≤ ∫ u in t₁..t₂, rf_sl_g D H U w a σ e j u := fun e =>
      intervalIntegral.integral_nonneg ht₂.1 fun u _ => rf_sl_g_nonneg D H U w a σ e j u
    have hIom : ∀ e, ∫ u in t₁..t₂, rf_sl_g D H U w a σ e j u ≤ rf_sl_om D H U w a σ τ2 e j := by
      intro e
      have hb : t₂ ≤ min τ2 (max σ (H.entry D j)) := le_min ht₂.2 (le_max_of_le_right hte)
      refine intervalIntegral.integral_mono_interval ht₁.1 ht₂.1 hb
        (ae_of_all _ fun u => rf_sl_g_nonneg D H U w a σ e j u) ?_
      exact rf_sl_g_ii D hD hN hpad H U w a σ e j hσ (le_min hστ (le_max_left _ _))
        ((min_le_left _ _).trans (hτt.trans htf))
    have hmain : ∀ e ∈ Big, (∫ u in t₁..t₂, rf_sl_g D H U w a σ e j u) ≤
        if e ∈ 𝒞 ∧ Q e then rf_sl_om D H U w a σ τ2 e (jm e) else 0 := by
      intro e heB
      rcases (hI0 e).eq_or_lt with h0 | h0
      · rw [← h0]
        split_ifs with h
        · exact hω0 e h.1
        · exact le_rfl
      have he𝒞 : e ∈ 𝒞 := by
        rw [h𝒞, Finset.mem_filter]
        exact ⟨heB, j, hjP, h0.trans_le (hIom e)⟩
      have hwit : ∃ u ∈ Icc t₁ t₂, rf_sl_g D H U w a σ e j u ≠ 0 := by
        by_contra hc
        have : ∫ u in t₁..t₂, rf_sl_g D H U w a σ e j u = 0 := by
          rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun u hu => by
            rw [uIcc_of_le ht₂.1] at hu
            by_contra h5
            exact hc ⟨u, hu, h5⟩)]
          simp
        linarith
      obtain ⟨u, hu, hg⟩ := hwit
      have hQe : Q e := by
        obtain ⟨i, hi, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
        rw [Finset.mem_filter] at hi
        obtain ⟨-, hr, -, hv, hb⟩ := hi
        have hu' := hsub hu
        have hu0 : u ∈ Icc 0 t := ⟨hσ.trans hu'.1, hu'.2.trans hτt⟩
        obtain ⟨c1, c2⟩ := rf_sl_centre ha hw hb
        have hxj := hpos u hu0 j hj (hu.2.trans hte)
        have hbj : D.bj j = sc eb N := by
          unfold Block.bj; rw [hj]; rfl
        rw [hQ]
        refine ⟨u, hu, ?_, ?_, ?_⟩
        · simp only [htubed]
          exact ⟨hu'.1, by linarith [hu'.2]⟩
        · simp only [htubed]
          show ‖((z e).1 + u • (z e).2) - (D.bar u j).1‖ ≤ W'
          have e1 : ((z e).1 + u • (z e).2) - (D.bar u j).1 =
              ((a * w) • (mx_pt e).1 - ((D.γ u i).1 - (u - σ) • (D.γ u i).2)) +
              (u - σ) • (w • (mx_pt e).2 - (D.γ u i).2) + ((D.γ u i).1 - (D.γ u j).1) +
              ((D.γ u j).1 - (D.bar u j).1) := by
            rw [← hz1 e he𝒞, hz2 e he𝒞]
            module
          have n2 : ‖(u - σ) • (w • (mx_pt e).2 - (D.γ u i).2)‖ ≤ a * w := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hu'.1])]
            exact mul_le_mul (by linarith [hu'.2]) c2 (norm_nonneg _) ha.le
          have n3 : ‖(D.γ u i).1 - (D.γ u j).1‖ ≤ sc eb N := hbj ▸ hr
          rw [e1]
          refine (norm_add₄_le).trans ?_
          linarith
        · simp only [htubed]
          show ‖(z e).2 - (D.bar u j).2‖ ≤ K' * U
          rw [hz2 e he𝒞]
          have h1 := norm_sub_le_norm_sub_add_norm_sub (w • (mx_pt e).2) (D.γ u i).2 (D.bar u j).2
          have hU0 : 0 ≤ U := hw.le.trans hwU
          have := mul_le_mul_of_nonneg_right hK' hU0
          linarith
      have hif : e ∈ 𝒞 ∧ Q e := ⟨he𝒞, hQe⟩
      rw [ite_eq_left hif]
      exact (hIom e).trans (hjmax e j hjP)
    refine (Finset.sum_le_sum hmain).trans ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) (fun e he _ => ?_)
    · rw [Finset.mem_filter] at he ⊢
      exact he.2
    · exact hω0 e (Finset.mem_filter.1 he).1
  rw [← hreindex] at hgoal
  simp only [hQ] at hgoal
  exact hgoal

end ChaosF.Proofs
