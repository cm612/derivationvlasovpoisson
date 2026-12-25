module

public import ChaosF.Section3.Proofs.DpSingle
public import ChaosF.Section3.Proofs.RegFinalDisp
public import ChaosF.Section3.Proofs.RegHyp
public import ChaosF.Section3.Proofs.RegHyp2
public import ChaosF.Section3.Proofs.RegBootClass
public import ChaosF.Section3.Proofs.HistoryCont

/-! # Part F, Section 3: the choice of the dyadic triple and the pigeonhole (prefix `dp_`)

`DpPartners` records the partners of a recipient `j` in one dyadic class (level `lf` of the impulse `𝒜_i` of the partner,
speed class `lU` of its initial relative velocity, and level `lg` of the target), with at least `M` contribution times.
`dp_dyadic` gives the dyadic classes of a positive number, and `dp_pigeon` is the pigeonhole step: a total impulse
`A` split over the classes, each class with a bound `a k` on the integral of each partner, forces one class with at
least `A/(|K| a k)` partners. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}

/-- The partners of `j` in one dyadic class: `lf` for `𝒜_i`, `lU` for the initial relative speed, `lg` for `max(δ°_j, 𝒜_j)`. -/
structure DpPartners (D : Block N) (H : Entries N) (j : Fin N) (uj : ℝ) (lg lf lU : ℕ) (b' M : ℝ)
    (Pn : Finset (Fin N)) (τ : Fin N → ℝ) : Prop where
  card : M ≤ (Pn.card : ℝ)
  time : ∀ i ∈ Pn, τ i ∈ Icc 0 uj
  disp : ∀ i ∈ Pn, H.Displaced D (τ i) i ∧ i ∉ D.grp j
  close : ∀ i ∈ Pn, D.r (τ i) i j ≤ b'
  level : ∀ i ∈ Pn, 2 ^ lf * sc ed0 N ≤ H.Amax D (τ i) i ∧ H.Amax D (τ i) i ≤ 2 ^ (lf + 1) * sc ed0 N
  speed : ∀ i ∈ Pn, 2 ^ lU * sc eU N ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ∧
    ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ 2 ^ (lU + 1) * sc eU N
  own : 2 ^ lg * sc ed0 N ≤ max (D.δ₀ j) (H.Amax D uj j) ∧ max (D.δ₀ j) (H.Amax D uj j) ≤ 2 ^ (lg + 1) * sc ed0 N

/-- Dyadic classes: every `x ≥ d > 0` lies in `[2^l d, 2^(l+1) d]` for some natural `l`. -/
lemma dp_dyadic {d x : ℝ} (hd : 0 < d) (hx : d ≤ x) : ∃ l : ℕ, 2 ^ l * d ≤ x ∧ x ≤ 2 ^ (l + 1) * d := by
  have hq : 1 ≤ x / d := by rw [le_div_iff₀ hd]; linarith
  have hk1 : 1 ≤ ⌊x / d⌋₊ := Nat.le_floor (by simpa using hq)
  have hkpos : ⌊x / d⌋₊ ≠ 0 := by omega
  have hA : 2 ^ Nat.log 2 ⌊x / d⌋₊ ≤ ⌊x / d⌋₊ := Nat.pow_log_le_self 2 hkpos
  have hB : ⌊x / d⌋₊ < 2 ^ (Nat.log 2 ⌊x / d⌋₊ + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hfl1 : ((⌊x / d⌋₊ : ℕ) : ℝ) ≤ x / d := Nat.floor_le (by positivity)
  have hfl2 : x / d < ((⌊x / d⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hA' : (2 : ℝ) ^ Nat.log 2 ⌊x / d⌋₊ ≤ ((⌊x / d⌋₊ : ℕ) : ℝ) := by exact_mod_cast hA
  have hB' : ((⌊x / d⌋₊ : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (Nat.log 2 ⌊x / d⌋₊ + 1) := by
    have : ⌊x / d⌋₊ + 1 ≤ 2 ^ (Nat.log 2 ⌊x / d⌋₊ + 1) := hB
    exact_mod_cast this
  refine ⟨Nat.log 2 ⌊x / d⌋₊, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right (hA'.trans hfl1) hd.le
    rwa [div_mul_cancel₀ _ hd.ne'] at this
  · have := mul_le_mul_of_nonneg_right ((lt_of_lt_of_le hfl2 hB').le) hd.le
    rwa [div_mul_cancel₀ _ hd.ne'] at this

/-- **Pigeonhole** (`dp_pigeon`): the impulse `A` of the partners `I`, which is at most the sum over the classes `K` of
the integrals of the partners over their class sets, forces a class `k` with `A/(|K| a k)` partners whose class set is nonempty. -/
lemma dp_pigeon {ι κ : Type*} (I : Finset ι) (K : Finset κ) (hK : K.Nonempty) (u₀ A : ℝ) (F : ι → ℝ → ℝ)
    (Q : ι → κ → Set ℝ) (a : κ → ℝ) (ha : ∀ k ∈ K, 0 < a k)
    (hQm : ∀ i ∈ I, ∀ k ∈ K, MeasurableSet (Q i k)) (hQsub : ∀ i ∈ I, ∀ k ∈ K, Q i k ⊆ Icc 0 u₀)
    (hF0 : ∀ i ∈ I, ∀ u, 0 ≤ F i u) (hFi : ∀ i ∈ I, IntegrableOn (F i) (Icc 0 u₀))
    (hcov : ∀ i ∈ I, ∀ u ∈ Icc 0 u₀, F i u ≠ 0 → ∃ k ∈ K, u ∈ Q i k)
    (hbd : ∀ i ∈ I, ∀ k ∈ K, (Q i k).Nonempty → ∫ u in Q i k, F i u ≤ a k)
    (hA : A ≤ ∑ i ∈ I, ∫ u in Icc 0 u₀, F i u) :
    ∃ k ∈ K, A / ((K.card : ℝ) * a k) ≤ ((I.filter fun i => (Q i k).Nonempty).card : ℝ) := by
  -- the integral over `Icc 0 u₀` is at most the sum of the integrals over the classes
  have hpart : ∀ i ∈ I, (∫ u in Icc 0 u₀, F i u) ≤ ∑ k ∈ K, ∫ u in Q i k, F i u := by
    intro i hi
    have hpt : ∀ u ∈ Icc 0 u₀, F i u ≤ ∑ k ∈ K, (Q i k).indicator (F i) u := by
      intro u hu
      by_cases h0 : F i u = 0
      · rw [h0]
        exact Finset.sum_nonneg fun k hk => by
          by_cases hm : u ∈ Q i k
          · rw [indicator_of_mem hm]; exact hF0 i hi u
          · rw [indicator_of_notMem hm]
      · obtain ⟨k, hk, hmem⟩ := hcov i hi u hu h0
        have hle := Finset.single_le_sum (f := fun k => (Q i k).indicator (F i) u)
          (fun k hk' => by
            by_cases hm : u ∈ Q i k
            · rw [indicator_of_mem hm]; exact hF0 i hi u
            · rw [indicator_of_notMem hm]) hk
        simpa [indicator_of_mem hmem] using hle
    have hint : (∫ u in Icc 0 u₀, F i u) ≤ ∫ u in Icc 0 u₀, ∑ k ∈ K, (Q i k).indicator (F i) u :=
      setIntegral_mono_on (hFi i hi) (integrable_finsetSum _ fun k hk =>
        ((hFi i hi).indicator (hQm i hi k hk)))  measurableSet_Icc hpt
    rw [integral_finsetSum _ fun k hk => ((hFi i hi).indicator (hQm i hi k hk))] at hint
    refine hint.trans (le_of_eq (Finset.sum_congr rfl fun k hk => ?_))
    rw [setIntegral_indicator (hQm i hi k hk), inter_eq_right.2 (hQsub i hi k hk)]
  -- each class contributes at most `a k` per nonempty class set
  have hcard : ∀ i ∈ I, ∀ k ∈ K, (∫ u in Q i k, F i u) ≤ if (Q i k).Nonempty then a k else 0 := by
    intro i hi k hk
    by_cases hne : (Q i k).Nonempty
    · simp only [hne, ite_true]; exact hbd i hi k hk hne
    · rw [not_nonempty_iff_eq_empty.1 hne]; simp
  have hsum : A ≤ ∑ k ∈ K, a k * ((I.filter fun i => (Q i k).Nonempty).card : ℝ) := by
    calc A ≤ ∑ i ∈ I, ∫ u in Icc 0 u₀, F i u := hA
      _ ≤ ∑ i ∈ I, ∑ k ∈ K, ∫ u in Q i k, F i u := Finset.sum_le_sum hpart
      _ = ∑ k ∈ K, ∑ i ∈ I, ∫ u in Q i k, F i u := Finset.sum_comm
      _ ≤ ∑ k ∈ K, ∑ i ∈ I, (if (Q i k).Nonempty then a k else 0) :=
          Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun i hi => hcard i hi k hk
      _ = ∑ k ∈ K, a k * ((I.filter fun i => (Q i k).Nonempty).card : ℝ) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- pigeonhole over the classes
  have hcardpos : (0 : ℝ) < K.card := by exact_mod_cast hK.card_pos
  have hconst : ∑ _k ∈ K, A / (K.card : ℝ) = A := by
    rw [Finset.sum_const, nsmul_eq_mul]
    field_simp
  obtain ⟨k, hk, hle⟩ := Finset.exists_le_of_sum_le hK (f := fun _ => A / (K.card : ℝ))
    (g := fun k => a k * ((I.filter fun i => (Q i k).Nonempty).card : ℝ)) (by rw [hconst]; exact hsum)
  refine ⟨k, hk, ?_⟩
  have hak := ha k hk
  calc A / ((K.card : ℝ) * a k) = (A / (K.card : ℝ)) / a k := (div_div _ _ _).symm
    _ ≤ (a k * ((I.filter fun i => (Q i k).Nonempty).card : ℝ)) / a k := div_le_div_of_nonneg_right hle hak.le
    _ = ((I.filter fun i => (Q i k).Nonempty).card : ℝ) := mul_div_cancel_left₀ _ hak.ne'

/-- The dyadic class `[2^l d, 2^(l+1) d]`. -/
def dpCls (d : ℝ) (l : ℕ) : Set ℝ := Icc (2 ^ l * d) (2 ^ (l + 1) * d)

/-- The level of a point of a dyadic class is at most any `L` with the point below `2^L d`. -/
lemma dp_cls_le {d x : ℝ} {l L : ℕ} (hd : 0 < d) (hx : x ∈ dpCls d l) (hxL : x ≤ 2 ^ L * d) : l ≤ L := by
  have h2 : (2 : ℝ) ^ l ≤ 2 ^ L := le_of_mul_le_mul_right (hx.1.trans hxL) hd
  exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h2

/-- `sc (ed0)` is a lower bound of every `δ₀`. -/
lemma dp_delta_ge {n : ℕ} (hn : 1 ≤ n) (D : Block n) (k : Fin n) : sc ed0 n ≤ D.δ₀ k := by
  unfold Block.δ₀
  split_ifs
  · exact le_rfl
  · have hx : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hl : 0 ≤ lStar * eP := by unfold lStar eP eta; norm_num
    have he : ed0 ≤ eD lStar := by unfold eD; linarith
    exact Real.rpow_le_rpow_of_exponent_le hx he

/-- The close displaced contributions of the label `i` (within `b'`) on `[0, tf]`. -/
def dpSb (D : Block N) (H : Entries N) (j : Fin N) (b' : ℝ) (i : Fin N) : Set ℝ :=
  Icc 0 D.tf ∩ {u | H.Displaced D u i ∧ D.r u i j ≤ b'}

/-- The displaced contributions of the label `i` at distance in `(b', sc eb]` on `[0, tf]`. -/
def dpSd (D : Block N) (H : Entries N) (j : Fin N) (b' : ℝ) (i : Fin N) : Set ℝ :=
  Icc 0 D.tf ∩ {u | H.Displaced D u i ∧ b' < D.r u i j ∧ D.r u i j ≤ sc eb N}

/-- The class set of the label `i` for the pair `(lf, lU)`: the close displaced times with the level of `𝒜_i`
in the class `lf` and the initial speed in the class `lU`. -/
noncomputable def dpQ (D : Block N) (H : Entries N) (j : Fin N) (uj b' : ℝ) (i : Fin N) (k : ℕ × ℕ) : Set ℝ :=
  if ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ∈ dpCls (sc eU N) k.2 then
    Icc 0 uj ∩ dpSb D H j b' i ∩ (Icc 0 D.tf ∩ {u | H.Amax D u i ∈ dpCls (sc ed0 N) k.1})
  else ∅

lemma dpSb_meas (D : Block N) (H : Entries N) (hD : D.Physical T pad f) (hn : 2 ≤ N) (hH : H.IsHistory D)
    (j : Fin N) (b' : ℝ) (i : Fin N) : MeasurableSet (dpSb D H j b' i) := by
  have e : dpSb D H j b' i = (Icc 0 D.tf ∩ {u | H.Displaced D u i}) ∩ (Icc 0 D.tf ∩ {u | D.r u i j ≤ b'}) := by
    ext u; simp only [dpSb, mem_inter_iff, mem_setOf_eq]; tauto
  rw [e]
  exact (rbc_disp_meas D hD hn H hH.range i).inter (closed_r D hD hn i j b').measurableSet

lemma dpSd_meas (D : Block N) (H : Entries N) (hD : D.Physical T pad f) (hn : 2 ≤ N) (hH : H.IsHistory D)
    (j : Fin N) (b' : ℝ) (i : Fin N) : MeasurableSet (dpSd D H j b' i) := by
  have e : dpSd D H j b' i = ((Icc 0 D.tf ∩ {u | H.Displaced D u i}) ∩ (Icc 0 D.tf ∩ {u | D.r u i j ≤ sc eb N})) ∩
      (Icc 0 D.tf \ (Icc 0 D.tf ∩ {u | D.r u i j ≤ b'})) := by
    ext u; simp only [dpSd, mem_inter_iff, mem_setOf_eq, mem_diff, not_and, not_le]; tauto
  rw [e]
  exact (((rbc_disp_meas D hD hn H hH.range i).inter (closed_r D hD hn i j (sc eb N)).measurableSet)).inter
    (measurableSet_Icc.diff (closed_r D hD hn i j b').measurableSet)

lemma dpLev_closed (D : Block N) (H : Entries N) (hD : D.Physical T pad f) (hn : 2 ≤ N) (hH : H.IsHistory D)
    (i : Fin N) (l : ℕ) : IsClosed (Icc 0 D.tf ∩ {u | H.Amax D u i ∈ dpCls (sc ed0 N) l}) :=
  (rh_Amax_contOn D hD hn H hH i).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Icc

lemma dpQ_meas (D : Block N) (H : Entries N) (hD : D.Physical T pad f) (hn : 2 ≤ N) (hH : H.IsHistory D)
    (j : Fin N) (uj b' : ℝ) (i : Fin N) (k : ℕ × ℕ) : MeasurableSet (dpQ D H j uj b' i k) := by
  unfold dpQ
  split_ifs
  · exact ((measurableSet_Icc.inter (dpSb_meas D H hD hn hH j b' i)).inter
      (dpLev_closed D H hD hn hH i k.1).measurableSet)
  · exact MeasurableSet.empty

lemma dpQ_sub (D : Block N) (H : Entries N) (j : Fin N) (uj b' : ℝ) (i : Fin N) (k : ℕ × ℕ) :
    dpQ D H j uj b' i k ⊆ Icc 0 uj ∩ dpSb D H j b' i := by
  unfold dpQ
  split_ifs
  · intro u hu; exact ⟨hu.1.1, hu.1.2⟩
  · exact Set.empty_subset _

lemma dpQ_mem (D : Block N) (H : Entries N) (j : Fin N) (uj b' : ℝ) (i : Fin N) (k : ℕ × ℕ) (u : ℝ)
    (hu : u ∈ dpQ D H j uj b' i k) :
    u ∈ Icc 0 uj ∧ H.Displaced D u i ∧ D.r u i j ≤ b' ∧ H.Amax D u i ∈ dpCls (sc ed0 N) k.1 ∧
      ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ∈ dpCls (sc eU N) k.2 := by
  unfold dpQ at hu
  split_ifs at hu with hw
  · exact ⟨hu.1.1, hu.1.2.2.1, hu.1.2.2.2, hu.2.2, hw⟩
  · exact absurd hu (Set.notMem_empty u)

/-- **Choice of the dyadic triple** (`dp_pick`), with the level bounds and the separation as hypotheses (the
caller supplies `hAm`, `hMx`, `hV` from the sampling bounds and `hSep` from `dp_sep`). -/
theorem dp_pick {Cf cf : ℝ} (hC : ChaosData T pad Cf cf f) (hn : 2 ≤ N)
    (hsm : 8 * sc eds N + 4 * max Cf 0 * sc eH N ≤ 1 / 100 * sc eUm N)
    (D : Block N) (H : Entries N) (hH : H.IsHistory D) (hD : D.Physical T pad f) (hpad : D.tf < pad)
    (j : Fin N) (hj : D.kind j ≠ Cls.secondary) {uj : ℝ} (huj : uj ∈ Icc 0 D.tf) (hje : uj ≤ H.entry D j)
    (hcim : D.δ₀ j + H.Amax D uj j ≤ H.Cimp D uj j)
    (b' : ℝ) (hb0 : 0 < b') (hbb : b' ≤ sc eb N)
    (hdisc : ∫ u in (0 : ℝ)..uj, ∑ i ∈ Finset.univ.filter (fun i => H.Displaced D u i ∧ i ∉ D.grp j ∧
        b' < D.r u i j ∧ D.r u i j ≤ sc eb N), D.F u i j ≤ (D.δ₀ j + H.Amax D uj j) / 2)
    (Lb : ℕ)
    (hAm : ∀ i : Fin N, ∀ u ∈ Icc 0 uj, H.Amax D u i ≤ 2 ^ Lb * sc ed0 N)
    (hMx : max (D.δ₀ j) (H.Amax D uj j) ≤ 2 ^ Lb * sc ed0 N)
    (hV : ∀ i : Fin N, ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ 2 ^ Lb * sc eU N)
    (hSep : ∀ i : Fin N, D.kind i ≠ Cls.secondary → i ∉ D.grp j → ∀ u ∈ Icc 0 D.tf, u ≤ H.entry D i →
      u ≤ H.entry D j → D.r u i j ≤ sc eb N → 10 * sc eU N ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖) :
    ∃ lg lf lU : ℕ, lg ≤ Lb ∧ lf ≤ Lb ∧ lU ≤ Lb ∧ ∃ (Pn : Finset (Fin N)) (τ : Fin N → ℝ),
      DpPartners D H j uj lg lf lU b'
        ((2 ^ lg * sc ed0 N) * (2 ^ lU * sc eU N) / (32 * Real.pi * ((Lb : ℝ) + 1) ^ 2 * (charge N / D.ε)))
        Pn τ := by
  classical
  have hn1 : 1 ≤ N := by omega
  have hujt0 : 0 ≤ uj := huj.1
  have hujt : uj ≤ D.tf := huj.2
  have hcharge : 0 ≤ charge N := by unfold charge; positivity
  have hchpos : 0 < charge N := by
    unfold charge
    have h0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    positivity
  have hε : 0 < D.ε := block_eps_pos D hn
  have hd0 : 0 < sc ed0 N := rs_sc_pos _ N hn1
  have hU0 : 0 < sc eU N := rs_sc_pos _ N hn1
  have hFnn : ∀ (u : ℝ) (i k : Fin N), 0 ≤ D.F u i k := fun u i k => by
    show 0 ≤ charge N * ‖coreForce D.ζ D.ε ((D.γ u i).1 - (D.γ u k).1)‖
    exact mul_nonneg hcharge (norm_nonneg _)
  have hFint : ∀ i : Fin N, IntegrableOn (fun u => D.F u i j) (Icc 0 uj) := fun i =>
    ((phys_F D hD hn i j).mono (Icc_subset_Icc le_rfl hujt)).integrableOn_Icc
  have hAmax0 : 0 ≤ H.Amax D uj j := rh_Amax_nonneg D hD H hH hujt0 j
  have hδ0 : sc ed0 N ≤ D.δ₀ j := dp_delta_ge hn1 D j
  -- the index set and the classes
  set I : Finset (Fin N) := Finset.univ.filter (fun i => i ∉ D.grp j) with hI
  set K : Finset (ℕ × ℕ) := Finset.range (Lb + 1) ×ˢ Finset.range (Lb + 1) with hK
  set Ind : Fin N → ℝ → ℝ := fun i => (dpSb D H j b' i).indicator (fun u => D.F u i j) with hInd
  set a : ℕ × ℕ → ℝ := fun k => 16 * Real.pi * (charge N / D.ε) / (2 ^ k.2 * sc eU N) with ha_def
  have hK_ne : K.Nonempty := ⟨(0, 0), by simp [hK]⟩
  have ha : ∀ k ∈ K, 0 < a k := fun k _ => by
    simp only [ha_def]
    have : 0 < 2 ^ k.2 * sc eU N := mul_pos (by positivity) hU0
    have : 0 < charge N / D.ε := div_pos hchpos hε
    positivity
  -- measurability, subsets, coverage
  have hQm : ∀ i ∈ I, ∀ k ∈ K, MeasurableSet (dpQ D H j uj b' i k) := fun i _ k _ =>
    dpQ_meas D H hD hn hH j uj b' i k
  have hQsub : ∀ i ∈ I, ∀ k ∈ K, dpQ D H j uj b' i k ⊆ Icc 0 uj := fun i _ k _ u hu =>
    (dpQ_sub D H j uj b' i k hu).1
  have hF0 : ∀ i ∈ I, ∀ u, 0 ≤ Ind i u := fun i _ u =>
    Set.indicator_nonneg (fun v _ => hFnn v i j) u
  have hFi : ∀ i ∈ I, IntegrableOn (Ind i) (Icc 0 uj) := fun i _ =>
    (hFint i).indicator (dpSb_meas D H hD hn hH j b' i)
  have hcov : ∀ i ∈ I, ∀ u ∈ Icc 0 uj, Ind i u ≠ 0 → ∃ k ∈ K, u ∈ dpQ D H j uj b' i k := by
    intro i hi u hu hF
    have huS : u ∈ dpSb D H j b' i := by
      by_contra h
      exact hF (Set.indicator_of_notMem h _)
    obtain ⟨hu_tf, hdisp, hr⟩ : u ∈ Icc 0 D.tf ∧ H.Displaced D u i ∧ D.r u i j ≤ b' := ⟨huS.1, huS.2.1, huS.2.2⟩
    have hiI : i ∉ D.grp j := (Finset.mem_filter.1 hi).2
    have hutf : u ≤ D.tf := hu_tf.2
    have hA0 : sc ed0 N ≤ H.Amax D u i := (dp_delta_ge hn1 D i).trans hdisp.2.2
    obtain ⟨lf, hlf⟩ := dp_dyadic hd0 hA0
    have hlf_le : lf ≤ Lb := dp_cls_le hd0 ⟨hlf.1, hlf.2⟩ (hAm i u hu)
    have hsp : 10 * sc eU N ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ :=
      hSep i hdisp.1 hiI u hu_tf (rfd_disp_lt D H hutf hdisp).le (hu.2.trans hje) (hr.trans hbb)
    obtain ⟨lU, hlU⟩ := dp_dyadic hU0 (show sc eU N ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ by linarith)
    have hlU_le : lU ≤ Lb := dp_cls_le hU0 ⟨hlU.1, hlU.2⟩ (hV i)
    refine ⟨(lf, lU), ?_, ?_⟩
    · simp only [hK, Finset.mem_product, Finset.mem_range]; constructor <;> omega
    · unfold dpQ
      split_ifs with hw
      · exact ⟨⟨hu, huS⟩, ⟨hu_tf, ⟨hlf.1, hlf.2⟩⟩⟩
      · exact absurd ⟨hlU.1, hlU.2⟩ hw
  have hbd : ∀ i ∈ I, ∀ k ∈ K, (dpQ D H j uj b' i k).Nonempty → ∫ u in dpQ D H j uj b' i k, Ind i u ≤ a k := by
    intro i hi k _ hne
    obtain ⟨u0, hu0⟩ := hne
    obtain ⟨-, hdisp, -, -, hw⟩ := dpQ_mem D H j uj b' i k u0 hu0
    have hiI : i ∉ D.grp j := (Finset.mem_filter.1 hi).2
    have hQt : dpQ D H j uj b' i k ⊆ Icc 0 uj := fun u hu => (dpQ_sub D H j uj b' i k hu).1
    have hQS : dpQ D H j uj b' i k ⊆ dpSb D H j b' i := fun u hu => (dpQ_sub D H j uj b' i k hu).2
    have hQe : ∀ u ∈ dpQ D H j uj b' i k, u ≤ H.entry D i ∧ u ≤ H.entry D j ∧ D.r u i j ≤ sc eb N := by
      intro u hu
      obtain ⟨hu', hdu, hru, -, -⟩ := dpQ_mem D H j uj b' i k u hu
      exact ⟨(rfd_disp_lt D H (hu'.2.trans hujt) hdu).le, hu'.2.trans hje, hru.trans hbb⟩
    have hUle : sc eU N ≤ 2 ^ k.2 * sc eU N :=
      le_mul_of_one_le_left hU0.le (one_le_pow₀ (by norm_num))
    have hsm' := dp_single hC hn hsm D H hH hD hpad (t := uj) hujt0 hujt i j hdisp.1 hj hiI
      (2 ^ k.2 * sc eU N) hUle hw.1 (dpQ D H j uj b' i k) (dpQ_meas D H hD hn hH j uj b' i k) hQt hQe
    have hint_eq : ∫ u in dpQ D H j uj b' i k, Ind i u = ∫ u in dpQ D H j uj b' i k, D.F u i j := by
      simp only [hInd]
      rw [setIntegral_indicator (dpSb_meas D H hD hn hH j b' i), inter_eq_left.2 hQS]
    rw [hint_eq]
    exact hsm'.1
  -- the impulse of the close partners and of the discarded partners
  have hsplit : ∀ u ∈ Icc 0 uj, (∑ i ∈ Finset.univ.filter (fun i => H.Displaced D u i ∧ i ∉ D.grp j ∧
      D.r u i j ≤ sc eb N), D.F u i j) = ∑ i ∈ I, (Ind i u + (dpSd D H j b' i).indicator (fun v => D.F v i j) u) := by
    intro u hu
    have hu' : u ∈ Icc 0 D.tf := ⟨hu.1, hu.2.trans hujt⟩
    rw [hI, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hInd, dpSb, dpSd, Set.indicator_apply, mem_inter_iff, mem_setOf_eq]
    by_cases hg : i ∈ D.grp j
    · simp [hg]
    · simp only [hg, not_false_eq_true, if_true, hu', true_and]
      all_goals (split_ifs <;> simp_all <;> linarith)
  have hsplitD : ∀ u ∈ Icc 0 uj, (∑ i ∈ Finset.univ.filter (fun i => H.Displaced D u i ∧ i ∉ D.grp j ∧
      b' < D.r u i j ∧ D.r u i j ≤ sc eb N), D.F u i j) = ∑ i ∈ I, (dpSd D H j b' i).indicator (fun v => D.F v i j) u := by
    intro u hu
    have hu' : u ∈ Icc 0 D.tf := ⟨hu.1, hu.2.trans hujt⟩
    rw [hI, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [dpSd, Set.indicator_apply, mem_inter_iff, mem_setOf_eq]
    by_cases hg : i ∈ D.grp j
    · simp [hg]
    · simp only [hg, not_false_eq_true, if_true, hu', true_and]
      all_goals (split_ifs <;> simp_all <;> linarith)
  have hintI : IntervalIntegrable (fun u => ∑ i ∈ I, Ind i u) volume 0 uj :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hujt0).2 (MeasureTheory.integrable_finsetSum _ fun i hi => hFi i hi)
  have hintS : IntervalIntegrable (fun u => ∑ i ∈ I, (dpSd D H j b' i).indicator (fun v => D.F v i j) u)
      volume 0 uj :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hujt0).2 (MeasureTheory.integrable_finsetSum _ fun i _ =>
      ((hFint i).indicator (dpSd_meas D H hD hn hH j b' i)))
  have hCim : H.Cimp D uj j = (∫ u in (0 : ℝ)..uj, ∑ i ∈ I, Ind i u) +
      ∫ u in (0 : ℝ)..uj, ∑ i ∈ I, (dpSd D H j b' i).indicator (fun v => D.F v i j) u := by
    unfold Entries.Cimp
    rw [min_eq_left hje, ← intervalIntegral.integral_add hintI hintS]
    apply intervalIntegral.integral_congr
    intro u hu
    dsimp only
    rw [uIcc_of_le hujt0] at hu
    rw [hsplit u hu, ← Finset.sum_add_distrib]
  have hDeq : ∫ u in (0 : ℝ)..uj, (∑ i ∈ Finset.univ.filter (fun i => H.Displaced D u i ∧ i ∉ D.grp j ∧
      b' < D.r u i j ∧ D.r u i j ≤ sc eb N), D.F u i j) =
      ∫ u in (0 : ℝ)..uj, ∑ i ∈ I, (dpSd D H j b' i).indicator (fun v => D.F v i j) u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hujt0] at hu
    exact hsplitD u hu
  have hsumI : ∫ u in (0 : ℝ)..uj, ∑ i ∈ I, Ind i u = ∑ i ∈ I, ∫ u in (0 : ℝ)..uj, Ind i u :=
    intervalIntegral.integral_finsetSum fun i hi =>
      (intervalIntegrable_iff_integrableOn_Icc_of_le hujt0).2 (hFi i hi)
  have hA : (D.δ₀ j + H.Amax D uj j) / 2 ≤ ∑ i ∈ I, ∫ u in Icc 0 uj, Ind i u := by
    have e : ∑ i ∈ I, ∫ u in Icc 0 uj, Ind i u = ∑ i ∈ I, ∫ u in (0 : ℝ)..uj, Ind i u := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_of_le hujt0, integral_Icc_eq_integral_Ioc]
    rw [e, ← hsumI]
    have h1 := hcim
    rw [hCim] at h1
    have h2 := hdisc
    rw [hDeq] at h2
    linarith
  -- pigeonhole over the classes
  obtain ⟨k, hkK, hk⟩ := dp_pigeon I K hK_ne uj ((D.δ₀ j + H.Amax D uj j) / 2) Ind
    (fun i k => dpQ D H j uj b' i k) a ha hQm hQsub hF0 hFi hcov hbd hA
  have hkm := Finset.mem_product.1 hkK
  have hk1 : k.1 ≤ Lb := by have := Finset.mem_range.1 hkm.1; omega
  have hk2 : k.2 ≤ Lb := by have := Finset.mem_range.1 hkm.2; omega
  obtain ⟨lg, hlg⟩ := dp_dyadic (x := max (D.δ₀ j) (H.Amax D uj j)) hd0 (hδ0.trans (le_max_left _ _))
  have hlg_le : lg ≤ Lb := dp_cls_le hd0 ⟨hlg.1, hlg.2⟩ hMx
  have hKc : (K.card : ℝ) = ((Lb : ℝ) + 1) ^ 2 := by
    simp only [hK, Finset.card_product, Finset.card_range]; push_cast; ring
  have hCE : 0 ≤ charge N / D.ε := div_nonneg hcharge hε.le
  have hcpos : 0 < 2 ^ k.2 * sc eU N := mul_pos (by positivity) hU0
  have hA_lb : 2 ^ lg * sc ed0 N / 2 ≤ (D.δ₀ j + H.Amax D uj j) / 2 := by
    have : max (D.δ₀ j) (H.Amax D uj j) ≤ D.δ₀ j + H.Amax D uj j :=
      max_le (by linarith) (by linarith)
    linarith [hlg.1]
  have hden : 0 < ((Lb : ℝ) + 1) ^ 2 * (16 * Real.pi * (charge N / D.ε)) := by
    have : 0 < charge N / D.ε := div_pos hchpos hε
    positivity
  have hMle : (2 ^ lg * sc ed0 N) * (2 ^ k.2 * sc eU N) /
      (32 * Real.pi * ((Lb : ℝ) + 1) ^ 2 * (charge N / D.ε))
      ≤ ((D.δ₀ j + H.Amax D uj j) / 2) / ((K.card : ℝ) * a k) := by
    rw [hKc]
    simp only [ha_def]
    calc (2 ^ lg * sc ed0 N) * (2 ^ k.2 * sc eU N) / (32 * Real.pi * ((Lb : ℝ) + 1) ^ 2 * (charge N / D.ε))
        = (2 ^ lg * sc ed0 N / 2) * (2 ^ k.2 * sc eU N) / (((Lb : ℝ) + 1) ^ 2 * (16 * Real.pi * (charge N / D.ε))) := by
          field_simp
          ring
      _ ≤ ((D.δ₀ j + H.Amax D uj j) / 2) * (2 ^ k.2 * sc eU N) / (((Lb : ℝ) + 1) ^ 2 * (16 * Real.pi * (charge N / D.ε))) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hA_lb hcpos.le) hden.le
      _ = ((D.δ₀ j + H.Amax D uj j) / 2) / (((Lb : ℝ) + 1) ^ 2 * (16 * Real.pi * (charge N / D.ε) / (2 ^ k.2 * sc eU N))) := by
          field_simp
  -- the partners
  have hτ : ∀ i ∈ I.filter (fun i => (dpQ D H j uj b' i k).Nonempty),
      (if h : (dpQ D H j uj b' i k).Nonempty then h.some else (0 : ℝ)) ∈ dpQ D H j uj b' i k := by
    intro i hi
    have hne := (Finset.mem_filter.1 hi).2
    rw [dif_pos hne]
    exact hne.some_mem
  refine ⟨lg, k.1, k.2, hlg_le, hk1, hk2, I.filter (fun i => (dpQ D H j uj b' i k).Nonempty),
    fun i => if h : (dpQ D H j uj b' i k).Nonempty then h.some else 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hMle.trans hk
  · intro i hi
    exact (dpQ_mem D H j uj b' i k _ (hτ i hi)).1
  · intro i hi
    have hiI : i ∉ D.grp j := (Finset.mem_filter.1 (Finset.mem_filter.1 hi).1).2
    exact ⟨(dpQ_mem D H j uj b' i k _ (hτ i hi)).2.1, hiI⟩
  · intro i hi
    exact (dpQ_mem D H j uj b' i k _ (hτ i hi)).2.2.1
  · intro i hi
    exact (dpQ_mem D H j uj b' i k _ (hτ i hi)).2.2.2.1
  · intro i hi
    exact (dpQ_mem D H j uj b' i k _ (hτ i hi)).2.2.2.2
  · exact hlg

end ChaosF.Proofs
