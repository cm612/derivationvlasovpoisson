module

public import ChaosF.Section3.Proofs.RbInit
public import ChaosF.Section3.Proofs.MkDataB

/-! # Part F, Section 3: dyadic speeds of `reach_bound` (prefix `rch_`)

`rch_speed`: all relative speeds `‖v_i(u) - v̄_j(u)‖` on `[0,t]` are at most `N⁴` (box bound `mk_box`
for the particles, `rg_bar_vel_change` for the reference).  `rch_int`: the restricted impulse sums are
interval integrable.  `rch_dyadic`: the impulse at speeds above `U_{c,r}(g)` is received at one
dyadic speed.
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology
open Entries VisitTest

/-- **Speeds on `[0,t]`**: the relative speed of any two labels is at most `N⁴`. -/
theorem rch_speed (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (hpadpos : 0 < pad)
    (K CR : ℝ) (hK : RegK T pad Cf cf K) (hCR : 1 ≤ CR) :
    ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ →
      D.Ready T pad Cf cf m₀ m₁ K CR f →
      ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t → ∀ i j : Fin N, ∀ u ∈ Icc 0 t,
        ‖(D.γ u i).2 - (D.bar u j).2‖ ≤ (N : ℝ) ^ 4 := by
  obtain ⟨Nnum, hNum⟩ := mk_numeric CR hCR
  obtain ⟨Npad, hPad⟩ := mk_pad pad hpadpos
  obtain ⟨Nc, hNc⟩ := exists_nat_ge (|Cf| + 3)
  refine ⟨max (max Nnum Npad) (max Nc 3), fun f N hN hN2 D hζD hR H hH n t hP i j u hu => ?_⟩
  have hNn : Nnum ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNp : Npad ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNc' : Nc ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN3 : 3 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hNR : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hCfN : |Cf| + 3 ≤ (N : ℝ) := le_trans hNc (by exact_mod_cast hNc')
  have hPhys := hR.physical
  obtain ⟨hcur, -, -⟩ := hP
  have ht0 : 0 ≤ t := hcur.2.1
  have htf : t ≤ D.tf := hcur.2.2.1
  obtain ⟨hβ1, hβ2⟩ := hPhys.beta
  obtain ⟨-, -, -, hN4, hN5, -⟩ := hNum N hNn hN3 D.β hβ1 hβ2
  have ht1 : t ≤ 1 := (htf.trans hPhys.range.2).trans hN5
  have hM : 8 / D.ε ^ 2 * t ≤ (N : ℝ) ^ 2 := by
    have h1 : 8 / D.ε ^ 2 * t ≤ 8 / D.ε ^ 2 * (2 * sc eH N) :=
      mul_le_mul_of_nonneg_left (htf.trans hPhys.range.2) (by positivity)
    exact h1.trans hN4
  have hpad : D.tf < pad := lt_of_le_of_lt hPhys.range.2 (hPad N hNp hN2)
  have hbox := mk_box D hPhys hN2 hNR hR.box ht0 htf ht1 hM
  have hu0 : 0 ≤ u := hu.1
  have hu1 : u ≤ 1 := hu.2.trans ht1
  have hA : ‖(D.γ u i).2‖ ≤ (N : ℝ) ^ 3 := (norm_snd_le _).trans (hbox i u hu)
  have hB : ‖(D.bar u j).2 - (D.bar 0 j).2‖ ≤ Cf * u :=
    rg_bar_vel_change D hPhys hpad hR.data j ⟨hu0, hu.2.trans htf⟩
  have hB0 : ‖(D.bar 0 j).2‖ ≤ (N : ℝ) ^ 2 := by
    rw [rg_bar_zero D hPhys hpad j]
    exact (norm_snd_le _).trans (hR.box j)
  have hC : Cf * u ≤ |Cf| := by nlinarith [le_abs_self Cf, abs_nonneg Cf]
  have hD1 : ‖(D.bar u j).2‖ ≤ ‖(D.bar 0 j).2‖ + ‖(D.bar u j).2 - (D.bar 0 j).2‖ :=
    norm_le_insert' _ _
  have hpow : (N : ℝ) ^ 3 + (N : ℝ) ^ 2 + |Cf| ≤ (N : ℝ) ^ 4 := by
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ 3) (by linarith : (0 : ℝ) ≤ (N : ℝ) - 3),
      mul_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ 2) (by linarith : (0 : ℝ) ≤ (N : ℝ) - 3),
      abs_nonneg Cf]
  calc ‖(D.γ u i).2 - (D.bar u j).2‖ ≤ ‖(D.γ u i).2‖ + ‖(D.bar u j).2‖ := norm_sub_le _ _
    _ ≤ (N : ℝ) ^ 3 + ((N : ℝ) ^ 2 + |Cf|) := by linarith
    _ ≤ (N : ℝ) ^ 4 := by linarith

/-- The positions and the velocities of the block are continuous on `[0,tf]`. -/
lemma rch_cont_pos {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N) (hD : D.Physical T pad f)
    (i : Fin N) : ContinuousOn (fun u => (D.γ u i).1) (Icc 0 D.tf) :=
  fun t ht => (hD.system.position i (Finset.mem_univ i) t ht).continuousWithinAt

lemma rch_cont_vel {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N) (hD : D.Physical T pad f)
    (i : Fin N) : ContinuousOn (fun u => (D.γ u i).2) (Icc 0 D.tf) :=
  fun t ht => (hD.system.velocity i (Finset.mem_univ i) t ht).continuousWithinAt

lemma rch_cont_bar {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N) (hD : D.Physical T pad f)
    (hpad : D.tf < pad) (j : Fin N) : ContinuousOn (fun u => (D.bar u j).2) (Icc 0 D.tf) :=
  fun t ht => (rg_bar_snd_hasDeriv D hD hpad j ht).continuousAt.continuousWithinAt

/-- The pair force is continuous in the time. -/
lemma rch_cont_F {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N) (hD : D.Physical T pad f)
    (hN : 2 ≤ N) (i j : Fin N) : ContinuousOn (fun u => D.F u i j) (Icc 0 D.tf) := by
  have hε : 0 < D.ε := block_eps_pos D hN
  have h1 := (rch_cont_pos D hD i).sub (rch_cont_pos D hD j)
  have h2 := (sv_norm_coreForce_cont hD.cut hε).comp_continuousOn h1
  exact continuousOn_const.mul h2

/-- The sets of times at which a label is current are measurable. -/
lemma rch_meas_cur {N : ℕ} (D : Block N) (H : Entries N) (i : Fin N) :
    MeasurableSet {u : ℝ | i ∈ H.cur D u} := by
  have hset : {u : ℝ | i ∈ H.cur D u} = (⋃ k ∈ (Finset.range H.len).filter (fun k => i ∈ D.grp (H.rep k)),
      Ici (H.time k)) ∪ {u : ℝ | i ∈ D.O} := by
    ext u
    simp only [Entries.cur, Set.mem_setOf_eq, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_range, Set.mem_iUnion, Set.mem_Ici, Set.mem_union, exists_prop]
    constructor
    · rintro (h | ⟨k, ⟨hk, hkt⟩, hi⟩)
      · exact Or.inr h
      · exact Or.inl ⟨k, ⟨hk, hi⟩, hkt⟩
    · rintro (⟨k, ⟨hk, hi⟩, hkt⟩ | h)
      · exact Or.inr ⟨k, ⟨hk, hkt⟩, hi⟩
      · exact Or.inl h
  rw [hset]
  refine MeasurableSet.union (Finset.measurableSet_biUnion _ fun k _ => measurableSet_Ici) ?_
  by_cases hi : i ∈ D.O
  · simp [hi]
  · simp [hi]

/-- **Integrability of the restricted impulse sums** on `[t₁,t₂] ⊆ [0,tf]`: the speed condition is
any measurable set `B` of speeds, the sum runs over the current labels with `r ≤ b_j`. -/
theorem rch_int {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N) (hD : D.Physical T pad f)
    (hpad : D.tf < pad) (hN : 2 ≤ N) (H : Entries N) (B : Set ℝ) (hB : MeasurableSet B) (j : Fin N)
    {t₁ t₂ : ℝ} (h₁ : t₁ ∈ Icc 0 D.tf) (h₂ : t₂ ∈ Icc 0 D.tf) (h12 : t₁ ≤ t₂) :
    IntervalIntegrable (fun u => ∑ i ∈ (H.cur D u).filter
      (fun i => D.r u i j ≤ D.bj j ∧ ‖(D.γ u i).2 - (D.bar u j).2‖ ∈ B), D.F u i j) volume t₁ t₂ := by
  have hSnm : NullMeasurableSet (Icc 0 D.tf) volume := measurableSet_Icc.nullMeasurableSet
  have hsub : Icc t₁ t₂ ⊆ Icc 0 D.tf := Icc_subset_Icc h₁.1 h₂.2
  -- one label: the restricted impulse is integrable on `[t₁,t₂]`
  have hterm : ∀ i : Fin N, IntegrableOn (fun u => if (i ∈ H.cur D u ∧ D.r u i j ≤ D.bj j ∧
      ‖(D.γ u i).2 - (D.bar u j).2‖ ∈ B) then D.F u i j else 0) (Icc t₁ t₂) volume := by
    intro i
    have hFc : ContinuousOn (fun u => D.F u i j) (Icc 0 D.tf) := rch_cont_F D hD hN i j
    have hrc : ContinuousOn (fun u => D.r u i j) (Icc 0 D.tf) :=
      ((rch_cont_pos D hD i).sub (rch_cont_pos D hD j)).norm
    have hsc : ContinuousOn (fun u => ‖(D.γ u i).2 - (D.bar u j).2‖) (Icc 0 D.tf) :=
      ((rch_cont_vel D hD i).sub (rch_cont_bar D hD hpad j)).norm
    have hμ : ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 D.tf) → ∀ A : Set ℝ, MeasurableSet A →
        NullMeasurableSet (g ⁻¹' A ∩ Icc 0 D.tf) volume := by
      intro g hg A hA
      have hae : AEMeasurable g (volume.restrict (Icc 0 D.tf)) := hg.aemeasurable measurableSet_Icc
      exact (nullMeasurableSet_restrict hSnm).1 (hae.nullMeasurableSet_preimage hA)
    have hnm : NullMeasurableSet ({u : ℝ | i ∈ H.cur D u} ∩
        (((fun u => D.r u i j) ⁻¹' Iic (D.bj j)) ∩ Icc 0 D.tf) ∩
        (((fun u => ‖(D.γ u i).2 - (D.bar u j).2‖) ⁻¹' B) ∩ Icc 0 D.tf)) volume :=
      ((rch_meas_cur D H i).nullMeasurableSet.inter (hμ _ hrc _ measurableSet_Iic)).inter (hμ _ hsc _ hB)
    have hset : ({u : ℝ | i ∈ H.cur D u} ∩
        (((fun u => D.r u i j) ⁻¹' Iic (D.bj j)) ∩ Icc 0 D.tf) ∩
        (((fun u => ‖(D.γ u i).2 - (D.bar u j).2‖) ⁻¹' B) ∩ Icc 0 D.tf)) =
        {u : ℝ | i ∈ H.cur D u ∧ D.r u i j ≤ D.bj j ∧ ‖(D.γ u i).2 - (D.bar u j).2‖ ∈ B} ∩ Icc 0 D.tf := by
      ext u
      simp only [mem_inter_iff, mem_setOf_eq, mem_preimage, mem_Iic]
      tauto
    rw [hset] at hnm
    have hFint : IntegrableOn (fun u => D.F u i j) (Icc t₁ t₂) volume :=
      (hFc.mono hsub).integrableOn_compact isCompact_Icc
    have hind : IntegrableOn (({u : ℝ | i ∈ H.cur D u ∧ D.r u i j ≤ D.bj j ∧
        ‖(D.γ u i).2 - (D.bar u j).2‖ ∈ B} ∩ Icc 0 D.tf).indicator (fun u => D.F u i j)) (Icc t₁ t₂) volume :=
      (integrableOn_indicator_iff hnm).2 (hFint.mono_set inter_subset_right)
    refine hind.congr_fun (fun u hu => ?_) measurableSet_Icc
    have huS : u ∈ Icc 0 D.tf := hsub hu
    by_cases hc : (i ∈ H.cur D u ∧ D.r u i j ≤ D.bj j ∧ ‖(D.γ u i).2 - (D.bar u j).2‖ ∈ B)
    · simp [Set.indicator_apply, hc, huS]
    · simp [Set.indicator_apply, hc]
  have hsum : IntervalIntegrable (fun u => ∑ i ∈ (Finset.univ : Finset (Fin N)),
      if (i ∈ H.cur D u ∧ D.r u i j ≤ D.bj j ∧ ‖(D.γ u i).2 - (D.bar u j).2‖ ∈ B) then D.F u i j else 0)
      volume t₁ t₂ := by
    have h := IntervalIntegrable.sum (μ := volume) (a := t₁) (b := t₂) (Finset.univ)
      (f := fun i u => if (i ∈ H.cur D u ∧ D.r u i j ≤ D.bj j ∧ ‖(D.γ u i).2 - (D.bar u j).2‖ ∈ B)
        then D.F u i j else 0)
      (fun i _ => (intervalIntegrable_iff_integrableOn_Icc_of_le h12).2 (hterm i))
    rw [Finset.sum_fn] at h
    exact h
  convert hsum using 1
  funext u
  rw [Finset.sum_filter]
  rw [← Finset.sum_subset (Finset.subset_univ (H.cur D u))
    (f := fun i => if (i ∈ H.cur D u ∧ D.r u i j ≤ D.bj j ∧ ‖(D.γ u i).2 - (D.bar u j).2‖ ∈ B)
      then D.F u i j else 0) (fun i _ hi => if_neg (fun h => hi h.1))]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hp : (D.r u i j ≤ D.bj j ∧ ‖(D.γ u i).2 - (D.bar u j).2‖ ∈ B)
  · simp [hi, hp]
  · simp [hi, hp]

/-- The exponents `v₁, v₂` of the speed levels lie in `[0,4]` on `[c_*, E_*]`. -/
lemma rch_v_range (g : ℝ) (hg1 : cStar ≤ g) (hg2 : g ≤ EStar) :
    0 ≤ v1 g ∧ v1 g ≤ 4 ∧ 0 ≤ v2 g ∧ v2 g ≤ 4 := by
  have hd : 0 < EStar - cStar := by unfold EStar cStar; norm_num
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (g - cStar) / (EStar - cStar) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; exact div_nonneg (by linarith) hd.le
  have hs1 : s ≤ 1 := by rw [hs]; exact (div_le_one hd).2 (by linarith)
  have key : ∀ y0 y1 : ℝ, 0 ≤ y0 → y0 ≤ 4 → 0 ≤ y1 → y1 ≤ 4 →
      0 ≤ affineLevel y0 y1 g ∧ affineLevel y0 y1 g ≤ 4 := by
    intro y0 y1 h0 h0' h1 h1'
    have e : affineLevel y0 y1 g = (1 - s) * y0 + s * y1 := by
      unfold affineLevel; rw [hs]; ring
    rw [e]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.2 hs1) h0, mul_nonneg hs0 h1]
    · nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 h0'), mul_nonneg hs0 (sub_nonneg.2 h1')]
  obtain ⟨a1, a2⟩ := key (32434 / 10000) (29040 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨b1, b2⟩ := key (30 / 10000) (7188 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨a1, a2, b1, b2⟩

/-- The lower and upper bounds of `U_{c,r}(g)`: `N^{-4 eP} ≤ U_{c,r}(g) ≤ 1` on `[c_*, E_*]`. -/
lemma rch_Uc_bounds (N : ℕ) (hN : 1 ≤ N) (r : Bool) (g : ℝ) (hg1 : cStar ≤ g) (hg2 : g ≤ EStar) :
    sc (-(4 * eP)) N ≤ Uc N r g ∧ Uc N r g ≤ 1 := by
  have heP : 0 ≤ eP := by unfold eP eta; norm_num
  have key : ∀ v : ℝ, 0 ≤ v → v ≤ 4 → sc (-(4 * eP)) N ≤ sc (-v * eP) N ∧ sc (-v * eP) N ≤ 1 := by
    intro v h0 h1
    constructor
    · exact rch_sc_mono N hN (by nlinarith [mul_nonneg (sub_nonneg.2 h1) heP])
    · unfold sc
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by nlinarith [mul_nonneg h0 heP])
  obtain ⟨a1, a2, b1, b2⟩ := rch_v_range g hg1 hg2
  unfold Uc
  cases r
  · exact key (v2 g) b1 b2
  · exact key (v1 g) a1 a2

/-- **The dyadic cover of the speeds**: a speed `w ∈ (c, 2^K c]` lies in one of the shells
`U/2 ≤ w ≤ 2U` with `U = 2^l (c/2)`, `1 ≤ l ≤ K`. -/
lemma rch_shell_cover (c w : ℝ) (hc : 0 < c) (hw : c < w) (K : ℕ) (hK : w ≤ 2 ^ K * c) :
    ∃ l ∈ Finset.Icc 1 K, (2 : ℝ) ^ l * (c / 2) / 2 ≤ w ∧ w ≤ 2 * ((2 : ℝ) ^ l * (c / 2)) := by
  classical
  have hex : ∃ l : ℕ, w ≤ 2 ^ l * c := ⟨K, hK⟩
  have h0 : w ≤ 2 ^ (Nat.find hex) * c := Nat.find_spec hex
  have hlK : Nat.find hex ≤ K := Nat.find_min' hex hK
  have hpos : 1 ≤ Nat.find hex := by
    by_contra h
    have h' : Nat.find hex = 0 := by omega
    rw [h'] at h0
    simp at h0
    linarith
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hprev : ¬ (w ≤ 2 ^ m * c) := Nat.find_min hex (by omega)
  push_neg at hprev
  refine ⟨Nat.find hex, Finset.mem_Icc.2 ⟨hpos, hlK⟩, ?_, ?_⟩
  · rw [hm] at h0 ⊢
    have e : (2 : ℝ) ^ (m + 1) * (c / 2) / 2 = 2 ^ m * c / 2 := by ring
    rw [e]
    have : (0 : ℝ) < 2 ^ m * c := by positivity
    linarith
  · rw [hm] at h0 ⊢
    have e : 2 * ((2 : ℝ) ^ (m + 1) * (c / 2)) = 2 ^ (m + 1) * c := by ring
    rw [e]; exact h0

/-- **The dyadic speed of an impulse** (`rch_dyadic`): an impulse `X` received at speeds above
`U_{c,r}(g)` on `[t₁,t₂]` is received at one dyadic speed `2^l (U_{c,r}(g)/2)`, `l ≤ C₁ log N`, with
the bound `U ≤ N⁵` and with the factor `C₁ log N` (pigeonhole over the shells). -/
theorem rch_dyadic (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (hpadpos : 0 < pad)
    (K CR : ℝ) (hK : RegK T pad Cf cf K) (hCR : 1 ≤ CR) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N,
      D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f →
      ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t → ∀ (r : Bool) (g : ℝ), IsLevel N g →
      cStar ≤ g → ∀ j : Fin N, D.kind j = .primary → ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ t →
      ∀ X : ℝ, X ≤ ∫ u in t₁..t₂, ∑ i ∈ (H.cur D u).filter
          (fun i => D.r u i j ≤ D.bj j ∧ Uc N r g < ‖(D.γ u i).2 - (D.bar u j).2‖), D.F u i j →
        0 < X → ∃ l : ℕ, (l : ℝ) ≤ C₁ * logScale N ∧ (2 : ℝ) ^ l * (Uc N r g / 2) ≤ (N : ℝ) ^ 5 ∧
          X / (C₁ * logScale N) ≤ H.shellImpulse D ((2 : ℝ) ^ l * (Uc N r g / 2)) t₁ t₂ j := by
  obtain ⟨Nspd, hspd⟩ := rch_speed ζ hζ T pad Cf cf m₀ m₁ hpadpos K CR hK hCR
  obtain ⟨Npad, hPad⟩ := mk_pad pad hpadpos
  have heP : 0 ≤ eP := by unfold eP eta; norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(4 * eP + 4) / Real.log 2 + 1, ?_, max Nspd Npad, fun f N hN hN2 D hζD hR H hH n t hP r g hg hcg j
    hj t₁ t₂ ht1 h12 ht2 X hXI hX0 => ?_⟩
  · have : 0 ≤ (4 * eP + 4) / Real.log 2 := div_nonneg (by linarith) hlog2.le
    linarith
  have hPhys := hR.physical
  have hcur := hP.1
  have htf : t ≤ D.tf := hcur.2.2.1
  have hsp := hspd f N (le_trans (le_max_left _ _) hN) hN2 D hζD hR H hH n t hP
  have hpad : D.tf < pad := lt_of_le_of_lt hPhys.range.2 (hPad N (le_trans (le_max_right _ _) hN) hN2)
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < N := by linarith
  have hcpos : 0 < Uc N r g := by unfold Uc; exact rch_sc_pos N hN2 _
  obtain ⟨hcl, hcu⟩ := rch_Uc_bounds N (by omega) r g hcg hg.1.2
  have hN4 : (1 : ℝ) ≤ (N : ℝ) ^ 4 := one_le_pow₀ hNR
  obtain ⟨n₀, hn₀a, hn₀b⟩ := exists_nat_pow_near (x := (N : ℝ) ^ 4 / Uc N r g) (y := 2)
    ((one_le_div hcpos).2 (by linarith)) (by norm_num)
  have hp1 : (2 : ℝ) ^ n₀ * Uc N r g ≤ (N : ℝ) ^ 4 := (le_div_iff₀ hcpos).1 hn₀a
  have hp2 : (N : ℝ) ^ 4 < (2 : ℝ) ^ (n₀ + 1) * Uc N r g := (div_lt_iff₀ hcpos).1 hn₀b
  -- the number of shells: `K = n₀ + 1` and `log`-bound
  have hlogK : ((n₀ + 1 : ℕ) : ℝ) ≤ ((4 * eP + 4) / Real.log 2 + 1) * logScale N := by
    have hLS : logScale N = Real.log (2 * N) := rfl
    rw [hLS]
    have hN2R : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    have hlogN : Real.log N ≤ Real.log (2 * N) := Real.log_le_log hNpos (by linarith)
    have hlog1 : 1 ≤ Real.log (2 * N) := by
      have h4 : Real.exp 1 ≤ 2 * N := by
        have := Real.exp_one_lt_d9
        linarith
      have := Real.log_le_log (Real.exp_pos 1) h4
      rwa [Real.log_exp] at this
    have hpowN : (2 : ℝ) ^ n₀ * (N : ℝ) ^ (-(4 * eP)) ≤ (N : ℝ) ^ 4 := by
      have hcl' : (N : ℝ) ^ (-(4 * eP)) ≤ Uc N r g := hcl
      exact le_trans (mul_le_mul_of_nonneg_left hcl' (by positivity)) hp1
    have hbig : (2 : ℝ) ^ n₀ ≤ (N : ℝ) ^ ((4 : ℝ) + 4 * eP) := by
      have e1 : (N : ℝ) ^ (-(4 * eP)) * (N : ℝ) ^ (4 * eP) = 1 := by
        rw [← Real.rpow_add hNpos]; simp
      have e2 : (N : ℝ) ^ ((4 : ℝ) + 4 * eP) = (N : ℝ) ^ (4 : ℝ) * (N : ℝ) ^ (4 * eP) :=
        Real.rpow_add hNpos _ _
      have e3 : (N : ℝ) ^ (4 : ℝ) = (N : ℝ) ^ (4 : ℕ) := by norm_cast
      calc (2 : ℝ) ^ n₀ = (2 : ℝ) ^ n₀ * ((N : ℝ) ^ (-(4 * eP)) * (N : ℝ) ^ (4 * eP)) := by
            rw [e1, mul_one]
        _ = ((2 : ℝ) ^ n₀ * (N : ℝ) ^ (-(4 * eP))) * (N : ℝ) ^ (4 * eP) := by ring
        _ ≤ (N : ℝ) ^ 4 * (N : ℝ) ^ (4 * eP) := mul_le_mul_of_nonneg_right hpowN (by positivity)
        _ = (N : ℝ) ^ ((4 : ℝ) + 4 * eP) := by rw [e2, e3]
    have hlogb := Real.log_le_log (by positivity) hbig
    rw [Real.log_pow, Real.log_rpow hNpos] at hlogb
    have hA : (n₀ : ℝ) ≤ ((4 * eP + 4) / Real.log 2) * Real.log N := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      nlinarith
    have hA0 : 0 ≤ (4 * eP + 4) / Real.log 2 := div_nonneg (by linarith) hlog2.le
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hlogN hA0]
  -- the integrability of the restricted sums, and the nonnegativity of the pair force
  have h₁ : t₁ ∈ Icc 0 D.tf := ⟨ht1, h12.trans (ht2.trans htf)⟩
  have h₂ : t₂ ∈ Icc 0 D.tf := ⟨ht1.trans h12, ht2.trans htf⟩
  have hFnn : ∀ u i, 0 ≤ D.F u i j := fun u i => by
    unfold Block.F Sparse.pairF
    exact mul_nonneg (sv_charge_nonneg N) (norm_nonneg _)
  have hInt_S := rch_int D hPhys hpad hN2 H (Ioi (Uc N r g)) measurableSet_Ioi j h₁ h₂ h12
  simp only [Set.mem_Ioi] at hInt_S
  have hInt_shell : ∀ l : ℕ, IntervalIntegrable (fun u => ∑ i ∈ (H.cur D u).filter
      (fun i => D.r u i j ≤ D.bj j ∧ (2 : ℝ) ^ l * (Uc N r g / 2) / 2 ≤ ‖(D.γ u i).2 - (D.bar u j).2‖ ∧
        ‖(D.γ u i).2 - (D.bar u j).2‖ ≤ 2 * ((2 : ℝ) ^ l * (Uc N r g / 2))), D.F u i j) volume t₁ t₂ := by
    intro l
    have := rch_int D hPhys hpad hN2 H (Icc ((2 : ℝ) ^ l * (Uc N r g / 2) / 2)
      (2 * ((2 : ℝ) ^ l * (Uc N r g / 2)))) measurableSet_Icc j h₁ h₂ h12
    simpa only [Set.mem_Icc] using this
  have hInt_sum : IntervalIntegrable (fun u => ∑ l ∈ Finset.Icc 1 (n₀ + 1), ∑ i ∈ (H.cur D u).filter
      (fun i => D.r u i j ≤ D.bj j ∧ (2 : ℝ) ^ l * (Uc N r g / 2) / 2 ≤ ‖(D.γ u i).2 - (D.bar u j).2‖ ∧
        ‖(D.γ u i).2 - (D.bar u j).2‖ ≤ 2 * ((2 : ℝ) ^ l * (Uc N r g / 2))), D.F u i j) volume t₁ t₂ := by
    have h := IntervalIntegrable.sum (μ := volume) (a := t₁) (b := t₂) (Finset.Icc 1 (n₀ + 1))
      (f := fun l u => ∑ i ∈ (H.cur D u).filter
        (fun i => D.r u i j ≤ D.bj j ∧ (2 : ℝ) ^ l * (Uc N r g / 2) / 2 ≤ ‖(D.γ u i).2 - (D.bar u j).2‖ ∧
          ‖(D.γ u i).2 - (D.bar u j).2‖ ≤ 2 * ((2 : ℝ) ^ l * (Uc N r g / 2))), D.F u i j)
      (fun l _ => hInt_shell l)
    rw [Finset.sum_fn] at h
    exact h
  -- pointwise: the impulse above `U_{c,r}` is at most the sum of the dyadic shells
  have hpt : ∀ u ∈ Icc t₁ t₂, (∑ i ∈ (H.cur D u).filter
      (fun i => D.r u i j ≤ D.bj j ∧ Uc N r g < ‖(D.γ u i).2 - (D.bar u j).2‖), D.F u i j) ≤
      ∑ l ∈ Finset.Icc 1 (n₀ + 1), ∑ i ∈ (H.cur D u).filter
      (fun i => D.r u i j ≤ D.bj j ∧ (2 : ℝ) ^ l * (Uc N r g / 2) / 2 ≤ ‖(D.γ u i).2 - (D.bar u j).2‖ ∧
        ‖(D.γ u i).2 - (D.bar u j).2‖ ≤ 2 * ((2 : ℝ) ^ l * (Uc N r g / 2))), D.F u i j := by
    intro u hu
    have hu' : u ∈ Icc 0 t := ⟨ht1.trans hu.1, hu.2.trans ht2⟩
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i _
    by_cases hQ : D.r u i j ≤ D.bj j ∧ Uc N r g < ‖(D.γ u i).2 - (D.bar u j).2‖
    · have hw : ‖(D.γ u i).2 - (D.bar u j).2‖ ≤ 2 ^ (n₀ + 1) * Uc N r g :=
        le_trans (hsp i j u hu') (le_of_lt hp2)
      obtain ⟨l, hl, h1, h2⟩ := rch_shell_cover (Uc N r g) _ hcpos hQ.2 (n₀ + 1) hw
      rw [if_pos hQ]
      have hsingle := Finset.single_le_sum (f := fun l' => if (D.r u i j ≤ D.bj j ∧
          (2 : ℝ) ^ l' * (Uc N r g / 2) / 2 ≤ ‖(D.γ u i).2 - (D.bar u j).2‖ ∧
          ‖(D.γ u i).2 - (D.bar u j).2‖ ≤ 2 * ((2 : ℝ) ^ l' * (Uc N r g / 2)))
          then D.F u i j else 0)
        (fun l' _ => by split_ifs <;> [exact hFnn u i; exact le_refl 0]) hl
      refine le_trans ?_ hsingle
      rw [if_pos ⟨hQ.1, h1, h2⟩]
    · rw [if_neg hQ]
      exact Finset.sum_nonneg (fun l' _ => by split_ifs <;> [exact hFnn u i; exact le_refl 0])
  -- the impulse above `U_{c,r}` is at most the sum of the shell impulses
  have hX1 : X ≤ ∑ l ∈ Finset.Icc 1 (n₀ + 1), H.shellImpulse D ((2 : ℝ) ^ l * (Uc N r g / 2)) t₁ t₂ j := by
    calc X ≤ _ := hXI
      _ ≤ ∫ u in t₁..t₂, ∑ l ∈ Finset.Icc 1 (n₀ + 1), ∑ i ∈ (H.cur D u).filter
          (fun i => D.r u i j ≤ D.bj j ∧ (2 : ℝ) ^ l * (Uc N r g / 2) / 2 ≤ ‖(D.γ u i).2 - (D.bar u j).2‖ ∧
            ‖(D.γ u i).2 - (D.bar u j).2‖ ≤ 2 * ((2 : ℝ) ^ l * (Uc N r g / 2))), D.F u i j :=
          intervalIntegral.integral_mono_on h12 hInt_S hInt_sum (fun u hu => hpt u hu)
      _ = ∑ l ∈ Finset.Icc 1 (n₀ + 1), ∫ u in t₁..t₂, ∑ i ∈ (H.cur D u).filter
          (fun i => D.r u i j ≤ D.bj j ∧ (2 : ℝ) ^ l * (Uc N r g / 2) / 2 ≤ ‖(D.γ u i).2 - (D.bar u j).2‖ ∧
            ‖(D.γ u i).2 - (D.bar u j).2‖ ≤ 2 * ((2 : ℝ) ^ l * (Uc N r g / 2))), D.F u i j :=
          intervalIntegral.integral_finsetSum (s := Finset.Icc 1 (n₀ + 1)) (fun l _ => hInt_shell l)
      _ = _ := rfl
  -- pigeonhole over the shells
  have hKpos : 1 ≤ n₀ + 1 := by omega
  have hKR : (0 : ℝ) < ((n₀ + 1 : ℕ) : ℝ) := by positivity
  have hconst : ∑ _l ∈ Finset.Icc 1 (n₀ + 1), X / ((n₀ + 1 : ℕ) : ℝ) = X := by
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have e : n₀ + 1 + 1 - 1 = n₀ + 1 := by omega
    rw [e]; push_cast; field_simp
  have hne : (Finset.Icc 1 (n₀ + 1)).Nonempty := ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hKpos⟩⟩
  obtain ⟨l, hl, hlev⟩ : ∃ l ∈ Finset.Icc 1 (n₀ + 1),
      X / ((n₀ + 1 : ℕ) : ℝ) ≤ H.shellImpulse D ((2 : ℝ) ^ l * (Uc N r g / 2)) t₁ t₂ j := by
    by_contra hcon
    push_neg at hcon
    have hlt := Finset.sum_lt_sum_of_nonempty hne (f := fun l => H.shellImpulse D
      ((2 : ℝ) ^ l * (Uc N r g / 2)) t₁ t₂ j) (g := fun _ => X / ((n₀ + 1 : ℕ) : ℝ)) hcon
    rw [hconst] at hlt
    linarith
  have hl2 := (Finset.mem_Icc.1 hl).2
  have hlR : (l : ℝ) ≤ ((n₀ + 1 : ℕ) : ℝ) := by exact_mod_cast hl2
  refine ⟨l, le_trans hlR hlogK, ?_, ?_⟩
  · have h2l : (2 : ℝ) ^ l ≤ 2 ^ (n₀ + 1) := pow_le_pow_right₀ (by norm_num) hl2
    have h5 : (N : ℝ) ^ 4 ≤ (N : ℝ) ^ 5 := pow_le_pow_right₀ hNR (by norm_num)
    have hc2 : 0 ≤ Uc N r g / 2 := by linarith
    calc (2 : ℝ) ^ l * (Uc N r g / 2) ≤ 2 ^ (n₀ + 1) * (Uc N r g / 2) :=
          mul_le_mul_of_nonneg_right h2l hc2
      _ = (2 : ℝ) ^ n₀ * Uc N r g := by ring
      _ ≤ (N : ℝ) ^ 4 := hp1
      _ ≤ (N : ℝ) ^ 5 := h5
  · have hdiv : X / (((4 * eP + 4) / Real.log 2 + 1) * logScale N) ≤ X / ((n₀ + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left hX0.le hKR (by exact_mod_cast hlogK)
    exact hdiv.trans hlev

end ChaosF.Proofs
