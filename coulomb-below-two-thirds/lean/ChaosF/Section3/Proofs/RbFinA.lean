module

public import ChaosF.Section3.Proofs.RbInit
public import ChaosF.Section3.Proofs.RbCross
public import ChaosF.Section3.Proofs.RbLow2
public import ChaosF.Section3.Proofs.HistoryCont
public import ChaosF.Section3.Proofs.DpSetup

/-! # Part F, Section 3: deterministic facts on `Y` and the amplitudes (prefix `rch_`)

`rch_y1`: `Y(t)` is the sum of the mixed impulses `A_j(t)`; `rch_y2`: the amplitude of a non-secondary
label is below `D_{E*}`; `rch_y3`: the dyadic levels between `d₀` and `D_{E*}`; `rch_y4`: the total of
`A_j(t)` over the primary labels with `𝒜_j(t) < d₀` is bounded by the mixed bound (via `rch_mixed_stop`).
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology Finset
open Entries VisitTest

variable {N : ℕ}

/-- A label outside the current set is not yet entered: `u ≤ entry i` (copy of `dps_le_entry`). -/
lemma rch_le_entry (D : Block N) (H : Entries N) (u : ℝ) (hu : u ≤ D.tf) (i : Fin N) (hi : i ∉ H.cur D u) :
    u ≤ H.entry D i := by
  by_contra hlt
  push_neg at hlt
  unfold Entries.entry at hlt
  split_ifs at hlt with hO
  · exact hi (by unfold Entries.cur; exact Finset.mem_union_left _ hO)
  · have hne : ({D.tf + 1} ∪ {t | ∃ n < H.len, i ∈ D.grp (H.rep n) ∧ t = H.time n} : Set ℝ).Nonempty :=
      ⟨D.tf + 1, Or.inl rfl⟩
    obtain ⟨b, hb, hbu⟩ := exists_lt_of_csInf_lt hne hlt
    rcases hb with hb | ⟨n, hn, hin, rfl⟩
    · rw [Set.mem_singleton_iff] at hb
      linarith
    · apply hi
      unfold Entries.cur
      rw [Finset.mem_union, Finset.mem_biUnion]
      right
      refine ⟨n, ?_, hin⟩
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hn, hbu.le⟩

/-- The amplitude of a non-secondary label up to its entry (copy of `dps_Amax_E`). -/
lemma rch_Amax_E {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N) (H : Entries N) (hD : D.Physical T pad f)
    (hn : 2 ≤ N) (hH : H.IsHistory D) (j : Fin N) (uj : ℝ) (huj : uj ∈ Icc 0 D.tf) (hje : uj ≤ H.entry D j)
    (hk : D.kind j ≠ Cls.secondary) (v : ℝ) (hv : v ∈ Icc 0 uj) : H.Amax D v j ≤ sc (eD EStar) N := by
  have hE0 : 0 ≤ sc (eD EStar) N := (dps_sc_pos hn _).le
  have hlt : ∀ w ∈ Ico 0 uj, H.Amax D w j ≤ sc (eD EStar) N := by
    intro w hw
    have hwD : w ∈ Icc 0 D.tf := ⟨hw.1, hw.2.le.trans huj.2⟩
    have h := dps_Amax_lt D H hD hH j hk w hwD (hw.2.trans_le hje)
    exact h.le.trans (dps_sc_mono (by omega) (dps_g0_le D j))
  rcases hv.2.lt_or_eq with h | h
  · exact hlt v ⟨hv.1, h⟩
  · rw [h]; exact dps_Amax_top D H hD hn hH j uj huj _ hE0 hlt

/-- `y2`: the amplitude of a non-secondary label stays below `D_{E*}` on `[0, t_f]`. -/
theorem rch_y2 {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N)
    (H : Entries N) (hH : H.IsHistory D) (j : Fin N) (t : ℝ) (ht : t ∈ Icc 0 D.tf)
    (hk : D.kind j ≠ Cls.secondary) : H.Amax D t j ≤ sc (eD EStar) N := by
  have hO0 : 0 ≤ D.tf := hD.range.1
  by_cases htj : t ≤ H.entry D j
  · exact rch_Amax_E D H hD hN hH j t ht htj hk t ⟨ht.1, le_rfl⟩
  · push_neg at htj
    have he0 : 0 ≤ H.entry D j := entry_nonneg D hO0 H hH.range j
    have hem : H.entry D j ∈ Icc 0 D.tf := ⟨he0, htj.le.trans ht.2⟩
    have hAmax : H.Amax D t j = H.Amax D (H.entry D j) j := by
      rw [rch_Amax_eq, rch_Amax_eq]
      refine Finset.sup'_congr _ rfl (fun i hi => ?_)
      have hie : H.entry D i = H.entry D j := rg_entry_eq_of_mem D H hD.omitted hi
      unfold Entries.A
      rw [hie, min_eq_right htj.le, min_self]
    rw [hAmax]
    exact rch_Amax_E D H hD hN hH j (H.entry D j) hem le_rfl hk (H.entry D j) ⟨he0, le_rfl⟩

/-- `y3`: the dyadic levels: `a ∈ [sc ed0, sc (eD E*)]` lies in `[2^l d₀, 2^{l+1} d₀]` for a level `g`. -/
theorem rch_y3 (hN : 2 ≤ N) (a : ℝ) (ha : sc ed0 N ≤ a) (ha' : a ≤ sc (eD EStar) N) :
    ∃ l : ℕ, ∃ g : ℝ, IsLevel N g ∧ sc (g * eP) N = (2 : ℝ) ^ l ∧
      (2 : ℝ) ^ l * sc ed0 N ≤ a ∧ a ≤ (2 : ℝ) ^ (l + 1) * sc ed0 N ∧
      (l : ℝ) ≤ EStar * eP / Real.log 2 * logScale N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : 1 ≤ N := by omega
  have hpos : 0 < sc ed0 N := dps_sc_pos hN _
  obtain ⟨l, hl1, hl2⟩ := dp_dyadic hpos ha
  have heP : 0 < eP := by unfold eP eta; norm_num
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hsc : ∀ x : ℝ, sc x N = Real.exp (x * Real.log N) := by
    intro x
    unfold sc
    rw [Real.rpow_def_of_pos hNpos]
    congr 1
    ring
  have hsplit : sc (eD EStar) N = sc ed0 N * sc (EStar * eP) N := by
    unfold eD
    exact dps_sc_add hN1 _ _
  have hS : (2 : ℝ) ^ l ≤ sc (EStar * eP) N := by
    have h' := hl1.trans ha'
    rw [hsplit, mul_comm ((2 : ℝ) ^ l)] at h'
    exact le_of_mul_le_mul_left h' hpos
  have hlog1 : (l : ℝ) * Real.log 2 ≤ EStar * eP * Real.log N := by
    have := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) l) hS
    rw [Real.log_pow, hsc, Real.log_exp] at this
    exact this
  have hlogLS : Real.log N ≤ logScale N := by
    unfold logScale RepulsiveChaos.logScale
    exact Real.log_le_log hNpos (by linarith)
  set c : ℝ := (l : ℝ) * Real.log 2 / Real.log N with hc
  set g : ℝ := c / eP with hg
  have hcl : c * Real.log N = (l : ℝ) * Real.log 2 := by
    rw [hc]; field_simp
  have hgeP : g * eP = c := by rw [hg]; field_simp
  have hc0 : 0 ≤ c := div_nonneg (mul_nonneg (Nat.cast_nonneg l) hL2.le) hlogN.le
  have hcE : c ≤ EStar * eP := by
    rw [hc, div_le_iff₀ hlogN]
    exact hlog1
  have hpow : sc (g * eP) N = (2 : ℝ) ^ l := by
    rw [hgeP, hsc, hcl, ← Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 2) l), Real.log_pow]
  refine ⟨l, g, ⟨⟨div_nonneg hc0 heP.le, ?_⟩, Or.inr ⟨l, hpow⟩⟩, hpow, hl1, hl2, ?_⟩
  · rw [hg, div_le_iff₀ heP]
    exact hcE
  · have h2 : (l : ℝ) * Real.log 2 ≤ EStar * eP * logScale N :=
      hlog1.trans (mul_le_mul_of_nonneg_left hlogLS (by unfold EStar eP eta; norm_num))
    rw [div_mul_eq_mul_div, le_div_iff₀ hL2]
    exact h2

/-- The integrand of `Y`, for the pair `(i, j)`: the current `i` and the label `j` not current. -/
lemma rch_gint (D : Block N) (H : Entries N) {T pad : ℝ} {f : ℝ → Phase → ℝ} (hD : D.Physical T pad f)
    (hN : 2 ≤ N) (j : Fin N) (t : ℝ) (ht : t ∈ Icc 0 D.tf) :
    IntervalIntegrable (fun u => ∑ i ∈ Finset.univ.filter (fun i => i ∈ H.cur D u ∧
      (j ∉ H.cur D u ∧ D.r u i j ≤ D.bj j)), D.F u i j) volume 0 t := by
  have hI : IntegrableOn (fun u => ∑ i ∈ Finset.univ.filter (fun i => i ∈ H.cur D u ∧
      (j ∉ H.cur D u ∧ D.r u i j ≤ D.bj j)), D.F u i j) (Icc 0 D.tf) := by
    convert integrableOn_filter_sum (fun u i => D.F u i j) (fun u i => i ∈ H.cur D u ∧
      (j ∉ H.cur D u ∧ D.r u i j ≤ D.bj j)) (fun i => phys_F D hD hN i j) (fun i => by
        have e : Icc 0 D.tf ∩ {u | i ∈ H.cur D u ∧ (j ∉ H.cur D u ∧ D.r u i j ≤ D.bj j)} =
            (Icc 0 D.tf ∩ {u | i ∈ H.cur D u}) ∩ ((Icc 0 D.tf ∩ {u | j ∉ H.cur D u}) ∩
              (Icc 0 D.tf ∩ {u | D.r u i j ≤ D.bj j})) := by
          ext u
          simp only [mem_inter_iff, mem_setOf_eq]
          tauto
        rw [e]
        exact (measurableSet_Icc.inter (mem_cur_meas D H i)).inter
          ((measurableSet_Icc.inter (mem_cur_meas D H j).compl).inter
            (closed_r D hD hN i j (D.bj j)).measurableSet)) using 4
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2 (hI.mono_set (Icc_subset_Icc le_rfl ht.2))

/-- The mixed impulse `A_j(t)` is the integral of the pair integrand up to `t`. -/
lemma rch_split {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N)
    (H : Entries N) (hH : H.IsHistory D) (j : Fin N) (t : ℝ) (ht : t ∈ Icc 0 D.tf) :
    ∫ u in (0 : ℝ)..t, ∑ i ∈ Finset.univ.filter (fun i => i ∈ H.cur D u ∧
      (j ∉ H.cur D u ∧ D.r u i j ≤ D.bj j)), D.F u i j = H.A D t j := by
  have hO0 : 0 ≤ D.tf := hD.range.1
  have hrange := hH.range
  have ht0 : 0 ≤ t := ht.1
  have he0 : 0 ≤ H.entry D j := entry_nonneg D hO0 H hrange j
  have hmt : min t (H.entry D j) ≤ t := min_le_left _ _
  have hm0 : 0 ≤ min t (H.entry D j) := le_min ht0 he0
  have hint := rch_gint D H hD hN j t ht
  have hIcc : ∀ c d : ℝ, 0 ≤ c → c ≤ d → d ≤ t → IntervalIntegrable (fun u => ∑ i ∈
      Finset.univ.filter (fun i => i ∈ H.cur D u ∧ (j ∉ H.cur D u ∧ D.r u i j ≤ D.bj j)), D.F u i j)
      volume c d := fun c d hc hcd hd => by
    refine intervalIntegrable_iff_integrableOn_Icc_of_le hcd |>.2 ?_
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le ht0).1 hint).mono_set
      (Icc_subset_Icc hc hd)
  have hnull : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ H.entry D j := by
    rw [ae_iff]
    simp
  have hset : ∀ u, j ∉ H.cur D u → Finset.univ.filter (fun i => i ∈ H.cur D u ∧
      (j ∉ H.cur D u ∧ D.r u i j ≤ D.bj j)) = (H.cur D u).filter (fun i => D.r u i j ≤ D.bj j) := by
    intro u hu
    ext i
    simp [hu]
  have h1 : ∫ u in (0 : ℝ)..min t (H.entry D j), ∑ i ∈ Finset.univ.filter (fun i => i ∈ H.cur D u ∧
      (j ∉ H.cur D u ∧ D.r u i j ≤ D.bj j)), D.F u i j =
      ∫ u in (0 : ℝ)..min t (H.entry D j), ∑ i ∈ (H.cur D u).filter (fun i => D.r u i j ≤ D.bj j),
        D.F u i j := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hnull] with u hu hIoc
    rw [uIoc_of_le hm0] at hIoc
    have hue : u < H.entry D j := lt_of_le_of_ne (hIoc.2.trans (min_le_right _ _)) hu
    have hjn : j ∉ H.cur D u := rch_notcur D H hO0 hrange hIoc.1.le hue
    show (∑ i ∈ Finset.univ.filter _, D.F u i j) = ∑ i ∈ (H.cur D u).filter _, D.F u i j
    rw [hset u hjn]
  have h2 : ∫ u in (min t (H.entry D j))..t, ∑ i ∈ Finset.univ.filter (fun i => i ∈ H.cur D u ∧
      (j ∉ H.cur D u ∧ D.r u i j ≤ D.bj j)), D.F u i j = 0 := by
    have hz : ∫ u in (min t (H.entry D j))..t, ∑ i ∈ Finset.univ.filter (fun i => i ∈ H.cur D u ∧
        (j ∉ H.cur D u ∧ D.r u i j ≤ D.bj j)), D.F u i j = ∫ u in (min t (H.entry D j))..t, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ (fun u hIoc => ?_))
      rw [uIoc_of_le hmt] at hIoc
      have hjc : j ∈ H.cur D u := by
        by_contra hjn
        have hle := rch_le_entry D H u (hIoc.2.trans ht.2) j hjn
        by_cases hte : t ≤ H.entry D j
        · rw [min_eq_left hte] at hIoc
          linarith [hIoc.1, hIoc.2]
        · rw [min_eq_right (not_le.1 hte).le] at hIoc
          linarith [hIoc.1]
      refine Finset.sum_eq_zero (fun i hi => ?_)
      exact ((Finset.mem_filter.1 hi).2.2.1 hjc).elim
    rw [hz, intervalIntegral.integral_zero]
  rw [rch_A_eq D H hO0 hrange j t ht0, ← intervalIntegral.integral_add_adjacent_intervals
    (hIcc 0 (min t (H.entry D j)) le_rfl hm0 hmt) (hIcc (min t (H.entry D j)) t hm0 hmt le_rfl),
    h1, h2, add_zero]

theorem rch_y1 {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N)
    (H : Entries N) (hH : H.IsHistory D) (t : ℝ) (ht : t ∈ Icc 0 D.tf) :
    H.Y D t = ∑ j ∈ Finset.univ, H.A D t j := by
  have hO0 : 0 ≤ D.tf := hD.range.1
  have hYint : ∀ u : ℝ, (∑ i ∈ H.cur D u, ∑ j ∈ Finset.univ.filter (fun j => j ∉ H.cur D u ∧
      D.r u i j ≤ D.bj j), D.F u i j) = ∑ j ∈ Finset.univ, ∑ i ∈ Finset.univ.filter (fun i =>
        i ∈ H.cur D u ∧ (j ∉ H.cur D u ∧ D.r u i j ≤ D.bj j)), D.F u i j := fun u =>
    Finset.sum_comm' (fun x y => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      tauto)
  have hY : H.Y D t = ∑ j ∈ Finset.univ, ∫ u in (0 : ℝ)..t, ∑ i ∈ Finset.univ.filter (fun i =>
      i ∈ H.cur D u ∧ (j ∉ H.cur D u ∧ D.r u i j ≤ D.bj j)), D.F u i j := by
    unfold Entries.Y
    simp only [hYint]
    exact intervalIntegral.integral_finsetSum (fun j _ => rch_gint D H hD hN j t ht)
  rw [hY]
  exact Finset.sum_congr rfl (fun j _ => rch_split D hD hN H hH j t ht)

/-- `A_j` is nondecreasing in the time (the integrand is nonnegative). -/
lemma rch_A_mono {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N)
    (H : Entries N) (hH : H.IsHistory D) (j : Fin N) (v w : ℝ) (hv : 0 ≤ v) (hvw : v ≤ w)
    (hw : w ∈ Icc 0 D.tf) : H.A D v j ≤ H.A D w j := by
  have he0 : 0 ≤ H.entry D j := entry_nonneg D hD.range.1 H hH.range j
  have hmw : min w (H.entry D j) ∈ Icc 0 D.tf :=
    ⟨le_min (hv.trans hvw) he0, (min_le_left _ _).trans hw.2⟩
  unfold Entries.A
  refine intervalIntegral.integral_mono_interval le_rfl (le_min hv he0) (min_le_min_right _ hvw) ?_ ?_
  · exact ae_of_all _ (fun u => Finset.sum_nonneg (fun i _ => dps_F_nonneg D u i j))
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hmw.1).2
      ((A_integrable D hD hN H j).mono_set (Icc_subset_Icc le_rfl hmw.2))

/-- `𝒜_j` is nondecreasing in the time. -/
lemma rch_Amax_mono {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N)
    (H : Entries N) (hH : H.IsHistory D) (j : Fin N) (v w : ℝ) (hv : 0 ≤ v) (hvw : v ≤ w)
    (hw : w ∈ Icc 0 D.tf) : H.Amax D v j ≤ H.Amax D w j := by
  rw [rch_Amax_eq, rch_Amax_eq]
  exact Finset.sup'_le _ _ (fun i hi => Finset.le_sup'_of_le _ hi (rch_A_mono D hD hN H hH i v w hv hvw hw))

/-- If `𝒜_j < x₀` on `[0, t]`, the first crossing time is beyond `t`. -/
lemma rch_cr_gt (D : Block N) (H : Entries N) (t x₀ : ℝ) (j : Fin N)
    (hall : ∀ v ∈ Icc 0 t, H.Amax D v j < x₀) : t < rch_cr D H t x₀ j := by
  unfold rch_cr
  split_ifs with h
  · obtain ⟨v, hv, hv'⟩ := h
    exact absurd (hall v hv) (not_lt.2 hv')
  · linarith

theorem rch_y4 (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (hpadpos : 0 < pad)
    (hM : rch_MixedStmt ζ hζ T pad Cf cf m₀ m₁) (K CR : ℝ) (hK : RegK T pad Cf cf K) (hCR : 1 ≤ CR) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N,
      D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f →
      ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
        ∑ j ∈ Finset.univ.filter (fun j => D.kind j = .primary ∧ H.Amax D t j < sc ed0 N), H.A D t j ≤
          C * logScale N ^ m * D.k * sc (ed0 + 2 * cStar * eP) N := by
  obtain ⟨C, hC, m, N₀, h⟩ := rch_mixed_stop ζ hζ T pad Cf cf m₀ m₁ hpadpos hM K CR hK hCR
  refine ⟨C, hC, m, N₀, fun f N hN hN2 D hζD hR H hH n t hP => ?_⟩
  have hD := hR.physical
  have hO0 : 0 ≤ D.tf := hD.range.1
  have hrange : ∀ i < H.len, H.time i ∈ Icc 0 D.tf := hH.range
  have ht0 : 0 ≤ t := hP.1.2.1
  have htf : t ≤ D.tf := hP.1.2.2.1
  have hcp : 0 ≤ cStar * eP := mul_nonneg (by unfold cStar; norm_num) (by unfold eP eta; norm_num)
  have hed : ed0 ≤ eD cStar := by unfold eD; linarith
  have hsc_le : sc ed0 N ≤ sc (eD cStar) N := rch_sc_mono N (by omega) hed
  have hcS : IsLevel N cStar := ⟨⟨by unfold cStar; norm_num, by unfold cStar EStar; norm_num⟩,
    Or.inl (by simp)⟩
  obtain ⟨stop, hstop⟩ : ∃ stop : Fin N → ℝ, ∀ j, stop j =
      if H.Amax D t j < sc ed0 N then min t (H.entry D j) else 0 := ⟨_, fun j => rfl⟩
  have hstop1 : ∀ j, 0 ≤ stop j ∧ stop j ≤ H.entry D j ∧ stop j ≤ t := by
    intro j
    have he0 := entry_nonneg D hO0 H hrange j
    rw [hstop j]
    split_ifs with hA
    · exact ⟨le_min ht0 he0, min_le_right _ _, min_le_left _ _⟩
    · exact ⟨le_rfl, he0, ht0⟩
  have hstop2 : ∀ j, ∀ u ∈ Icc 0 (stop j), u ≤ rch_cr D H t (sc (eD cStar) N) j := by
    intro j u hu
    rw [hstop j] at hu
    split_ifs at hu with hA
    · have hut : u ≤ t := hu.2.trans (min_le_left _ _)
      refine hut.trans (rch_cr_gt D H t (sc (eD cStar) N) j (fun v hv => ?_)).le
      have hmono := rch_Amax_mono D hD hN2 H hH j v t hv.1 hv.2 ⟨ht0, htf⟩
      linarith
    · have hu0 : u = 0 := le_antisymm hu.2 hu.1
      rw [hu0]
      exact rch_cr_nonneg D H t _ ht0 j
  have hmain := h f N hN hN2 D hζD hR H hH n t hP cStar hcS le_rfl stop hstop1
    (fun j _ u hu => Or.inl (hstop2 j u hu))
  have hA0 : ∀ j, H.A D 0 j = 0 := by
    intro j
    unfold Entries.A
    rw [min_eq_left (entry_nonneg D hO0 H hrange j)]
    simp
  have hsum : ∑ j ∈ Finset.univ.filter (fun j => D.kind j = .primary ∧ H.Amax D t j < sc ed0 N),
      H.A D t j = ∑ j ∈ Finset.univ.filter (fun j => D.kind j = .primary), H.A D (stop j) j := by
    rw [Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hP' : D.kind j = .primary
    · by_cases hA : H.Amax D t j < sc ed0 N
      · rw [if_pos ⟨hP', hA⟩, if_pos hP', hstop j, if_pos hA, rch_A_min]
      · rw [if_neg (fun hc => hA hc.2), if_pos hP', hstop j, if_neg hA, hA0]
    · rw [if_neg (fun hc => hP' hc.1), if_neg hP']
  rw [hsum]
  exact hmain

end ChaosF.Proofs

end
