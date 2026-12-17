module

public import CoulombCutoff.Infra.VP.LocalIteration
public import CoulombCutoff.Infra.VP.Glue
public import CoulombCutoff.Infra.VP.AprioriBound

/-!
# Continuation forward in time (A.I5.3)

Part of the decomposition of A.I5.3 (route in `harness/notes/A.I5.md`; paper: rev4 L277--279,
Grass, Thm 4.2.1). Continuation without uniqueness: a solution on `(-δ₀, S)` is extended by
restarting at a time `t₁ ∈ [S - h, S)` with the local existence theorem and gluing at `t₁` only
(`IsClassicalVPSolutionOn.glue`). The restart datum `f t₁` is a local datum with tail constant
`A(ω, T, c, M, B)` by the Lagrangian a priori bound (`vpFlowOn_apriori`, A.I5.1, which applies to
solutions on intervals via `exists_vpFlowOn`), so the step `h` depends only on `T`, and a
sequence of extensions exhausts `(-δ₀, ∞)`.

The bound on `∇ log f t` needed for a restart is not a consequence of `IsClassicalVPSolutionOn`
(which does not bound `∇ₓE` in `x`): it is carried along (`IsGoodForward`), from the local
existence theorem.

Main declarations: `IsGoodForward`, `isLocalDatum_of_solutionOn`, `vp_extend_forward`,
`exists_limit_of_extend`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set Filter

/-- A forward solution on `(-δ₀, S)` with datum `f_in` at `0`, and `∇ log f_t` bounded for each
`t ∈ [0, S)` (the restart property). -/
def IsGoodForward (ω δ₀ : ℝ) (fin : Phase → ℝ) (S : ℝ) (f : ℝ → Phase → ℝ) : Prop :=
  IsClassicalVPSolutionOn ω (Ioo (-δ₀) S) f ∧ f 0 = fin ∧
    ∀ t ∈ Ico 0 S, ∃ B₁ : ℝ, ∀ z, ‖fderiv ℝ (fun z => Real.log (f t z)) z‖ ≤ B₁

/-- The time-`t` slice of a solution with short datum is a local datum with tail constant
depending only on `ω, T, c, M, B` (C2, M, ~80 lines). Hint: `exists_vpFlowOn` gives the frame on
`[0, t]`; `vpFlowOn_apriori` gives `‖E_s‖ ≤ C` on `[0, t]`, so the frozen field is bounded by `C`
and `DispLe φ t (1 + C T)` (`norm_image_sub_le_of_norm_deriv_le_segment'` on the velocity);
`IsVPFlowOn.le_exp_of_dispLe` with `IsShortDatum.exists_le_exp` gives
`f t z ≤ A e^{c(1 + C T)} e^{-c|v|}`; positivity from `transport`; mass and integrability from
`IsVPFlowOn.mass`; `C¹` of the slice from `contDiffOn` on the open set `J ×ˢ univ`
(`ContDiffOn.comp` with `z ↦ (t, z)`). -/
theorem isLocalDatum_of_solutionOn {ω : ℝ} (hω : ω = 1 ∨ ω = -1) (T c M B : ℝ) :
    ∃ A : ℝ, ∀ (J : Set ℝ) (fin : Phase → ℝ) (f : ℝ → Phase → ℝ) (t : ℝ),
      IsShortDatum c M B fin → IsClassicalVPSolutionOn ω J f → (0 : ℝ) ∈ J → t ∈ J → 0 ≤ t →
      t ≤ T → f 0 = fin →
      (∃ B₁ : ℝ, ∀ z, ‖fderiv ℝ (fun z => Real.log (f t z)) z‖ ≤ B₁) → IsLocalDatum A c (f t) := by
  obtain ⟨C, hC⟩ := vpFlowOn_apriori hω T c M B
  obtain ⟨A₀, hA₀0, hA₀⟩ := IsShortDatum.exists_le_exp c M B
  refine ⟨A₀ * Real.exp (c * (|C| * |T|)), fun J fin f t hfin hf h0 ht ht0 htT hf0 hB₁ => ?_⟩
  have hc := hfin.c_pos
  obtain ⟨G, φ, hfl⟩ := exists_vpFlowOn hf h0 ht ht0 hf0
  have htI : t ∈ Icc 0 t := ⟨ht0, le_rfl⟩
  -- velocity displacement on `[0, t]`: `‖E_s‖ ≤ C` there
  have hdisp : DispLe φ t (|C| * |T|) := by
    intro s hs z
    have hd' : ∀ r, HasDerivAt (fun r => (φ r 0 z).2) (G r (φ r 0 z).1) r := fun r =>
      (hfl.deriv 0 z r).snd
    have hd : ∀ r ∈ Icc 0 s,
        HasDerivWithinAt (fun r => (φ r 0 z).2) (G r (φ r 0 z).1) (Icc 0 s) r :=
      fun r _ => (hd' r).hasDerivWithinAt
    have hbd : ∀ r ∈ Ico 0 s, ‖G r (φ r 0 z).1‖ ≤ |C| := by
      intro r hr
      have hr' : r ∈ Icc 0 t := ⟨hr.1, hr.2.le.trans hs.2⟩
      rw [hfl.field_eq r hr']
      exact (hC fin f t G φ hfin hfl htT r hr' _).2.trans (le_abs_self C)
    have h1 := norm_image_sub_le_of_norm_deriv_le_segment' hd hbd s ⟨hs.1, le_rfl⟩
    simp only [hfl.self, sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hs.2.trans (htT.trans (le_abs_self T)))
      (abs_nonneg C))
  have htail := hfl.le_exp_of_dispLe hA₀0.le (hA₀ fin hfin) hc.le le_rfl hdisp t htI
  have hft : f t = fin ∘ φ 0 t := funext fun z => hfl.transport t htI z
  refine ⟨hc, fun z => ?_, ?_, hf.integrable t ht, ?_, fun z => ?_, hB₁⟩
  · rw [hft]; exact hfin.pos _
  · -- `C¹` of the slice, from joint `C¹` on the open set `J × Phase`
    have hopen : IsOpen (J ×ˢ (univ : Set Phase)) := hf.isOpen.prod isOpen_univ
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    have h1 : ContDiffAt ℝ 1 (fun p : ℝ × Phase => f p.1 p.2) (t, z) :=
      hf.contDiffOn.contDiffAt (hopen.mem_nhds ⟨ht, mem_univ z⟩)
    exact h1.comp z (contDiffAt_const.prodMk contDiffAt_id)
  · rw [hft]
    exact ((hfl.measurePreserving 0 t).integral_comp (hfl.measurableEmbedding 0 t) fin).trans
      hfin.integral_eq_one
  · refine (htail z).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hA₀0.le
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have := le_max_right 0 (‖z.2‖ - |C| * |T|)
    nlinarith

/-- One continuation step (C6, M, ~120 lines): the step `h ∈ (0, 1]` depends only on
`ω, c, M, B, T`. Hint: `A` from `isLocalDatum_of_solutionOn ω T c M B`, `δ` from
`vp_local_existence_uniform ω A c`, `h = min 1 (δ / 2)`; restart time `t₁ = max 0 (S - h)`
(`0 ≤ t₁ < S ≤ T`); local solution `u` from `f t₁`, shifted by `t₁`
(`IsClassicalVPSolutionOn.timeShift`, on `(t₁ - δ, t₁ + δ)`); `g = glueAt t₁ f (u (· - t₁))`
(`IsClassicalVPSolutionOn.glue`), whose domain contains `(-δ₀, S + h)` (`t₁ + δ ≥ S + h`), then
`mono`; `g 0 = f 0` and `g t = f t` for `t ≤ S - 1 ≤ t₁` (`glueAt_of_le`); the `∇ log` bounds come
from `f` for `t ≤ t₁` and from `u` for `t ≥ t₁` (`glueAt_of_ge`). -/
theorem vp_extend_forward {ω : ℝ} (hω : ω = 1 ∨ ω = -1) (c M B δ₀ : ℝ) (hδ₀ : 0 < δ₀) (T : ℝ) :
    ∃ h : ℝ, 0 < h ∧ ∀ (fin : Phase → ℝ) (S : ℝ) (f : ℝ → Phase → ℝ), IsShortDatum c M B fin →
      0 < S → S ≤ T → IsGoodForward ω δ₀ fin S f →
      ∃ g, IsGoodForward ω δ₀ fin (S + h) g ∧ ∀ t ≤ S - 1, g t = f t := by
  obtain ⟨A, hA⟩ := isLocalDatum_of_solutionOn hω T c M B
  obtain ⟨δ, hδ, hloc⟩ := vp_local_existence_uniform hω A c
  have hh0 : 0 < min 1 (δ / 2) := lt_min one_pos (half_pos hδ)
  refine ⟨min 1 (δ / 2), hh0, fun fin S f hfin hS hST hf => ?_⟩
  have hh1 : min 1 (δ / 2) ≤ 1 := min_le_left _ _
  have hh2 : min 1 (δ / 2) ≤ δ / 2 := min_le_right _ _
  obtain ⟨hfs, hf0, hfB⟩ := hf
  -- restart time `t₁ = max 0 (S - h) ∈ [0, S)`
  set t₁ := max 0 (S - min 1 (δ / 2)) with ht₁
  have ht₁0 : 0 ≤ t₁ := le_max_left _ _
  have ht₁S : t₁ < S := max_lt hS (by linarith)
  have ht₁h : S - min 1 (δ / 2) ≤ t₁ := le_max_right _ _
  have ht₁J : t₁ ∈ Ioo (-δ₀) S := ⟨by linarith, ht₁S⟩
  have hdat : IsLocalDatum A c (f t₁) :=
    hA (Ioo (-δ₀) S) fin f t₁ hfin hfs ⟨by linarith, hS⟩ ht₁J ht₁0 (ht₁S.le.trans hST) hf0
      (hfB t₁ ⟨ht₁0, ht₁S⟩)
  -- local solution from `f t₁`, shifted to start at `t₁`
  obtain ⟨u, hu, hu0, huB⟩ := hloc (f t₁) hdat
  have hus := hu.timeShift t₁
  have h0 : f t₁ = (fun t => u (t - t₁)) t₁ := by
    show f t₁ = u (t₁ - t₁)
    rw [sub_self, hu0]
  have ht₁J₂ : t₁ ∈ (fun t : ℝ => t - t₁) ⁻¹' Ioo (-δ) δ := by
    show t₁ - t₁ ∈ Ioo (-δ) δ
    rw [sub_self]; exact ⟨by linarith, hδ⟩
  have hg := hfs.glue hus ht₁J ht₁J₂ h0
  have hsub : Ioo (-δ₀) (S + min 1 (δ / 2)) ⊆
      (Ioo (-δ₀) S ∩ Iic t₁) ∪ ((fun t : ℝ => t - t₁) ⁻¹' Ioo (-δ) δ ∩ Ici t₁) := by
    intro t ht
    rcases le_or_gt t t₁ with hle | hlt
    · exact Or.inl ⟨⟨ht.1, hle.trans_lt ht₁S⟩, hle⟩
    · refine Or.inr ⟨?_, hlt.le⟩
      show t - t₁ ∈ Ioo (-δ) δ
      exact ⟨by linarith, by linarith [ht.2]⟩
  refine ⟨glueAt t₁ f (fun t => u (t - t₁)),
    ⟨hg.mono isOpen_Ioo ordConnected_Ioo hsub, ?_, ?_⟩, ?_⟩
  · rw [glueAt_of_le ht₁0, hf0]
  · intro t ht
    rcases le_or_gt t t₁ with hle | hlt
    · rw [glueAt_of_le hle]; exact hfB t ⟨ht.1, hle.trans_lt ht₁S⟩
    · rw [glueAt_of_ge h0 hlt.le]
      exact huB (t - t₁) ⟨by linarith, by linarith [ht.2]⟩
  · intro t ht
    rw [glueAt_of_le (by linarith)]

/-- Exhaustion by successive extensions (C7, M, ~100 lines; abstract). Hint: choose the
extension (`Classical.choose`) with `T = ⌈S⌉₊` and iterate (`Nat.rec`) from `(S₀, f₀)`:
`Sₙ₊₁ = Sₙ + h(⌈Sₙ⌉₊)`; if `Sₙ ≤ K` for all `n` then every step is at least
`min_{k ≤ ⌈K⌉₊} h k > 0`, a contradiction, so `Sₙ → ∞`; consistency `F m t = F n t` for
`t ≤ Sₙ - 1`, `m ≥ n`, by induction (`Sₙ - 1 ≤ Sₘ - 1`); `f t = F n t` for the first `n` with
`t ≤ Sₙ - 1` (`Nat.find`). -/
theorem exists_limit_of_extend {X : Type*} (P : ℝ → (ℝ → X) → Prop) {S₀ : ℝ} {f₀ : ℝ → X}
    (hS₀ : 0 < S₀) (h₀ : P S₀ f₀)
    (hext : ∀ T : ℝ, ∃ h : ℝ, 0 < h ∧ ∀ (S : ℝ) (f : ℝ → X), 0 < S → S ≤ T → P S f →
      ∃ g, P (S + h) g ∧ ∀ t ≤ S - 1, g t = f t) :
    ∃ (S : ℕ → ℝ) (F : ℕ → ℝ → X) (f : ℝ → X), Monotone S ∧ Tendsto S atTop atTop ∧
      (∀ n, 0 < S n ∧ P (S n) (F n)) ∧ ∀ n, ∀ t ≤ S n - 1, f t = F n t := by
  classical
  choose H hH hG using hext
  -- one extension step on the subtype of admissible pairs
  let Q := {p : ℝ × (ℝ → X) // 0 < p.1 ∧ P p.1 p.2}
  let step : Q → Q := fun q =>
    ⟨(q.1.1 + H (⌈q.1.1⌉₊ : ℝ),
        Classical.choose (hG _ q.1.1 q.1.2 q.2.1 (Nat.le_ceil _) q.2.2)),
      add_pos q.2.1 (hH _), (Classical.choose_spec (hG _ q.1.1 q.1.2 q.2.1 (Nat.le_ceil _) q.2.2)).1⟩
  have hstep : ∀ q : Q, (step q).1.1 = q.1.1 + H (⌈q.1.1⌉₊ : ℝ) ∧
      ∀ t ≤ q.1.1 - 1, (step q).1.2 t = q.1.2 t := fun q =>
    ⟨rfl, (Classical.choose_spec (hG _ q.1.1 q.1.2 q.2.1 (Nat.le_ceil _) q.2.2)).2⟩
  let seq : ℕ → Q := fun n => Nat.rec ⟨(S₀, f₀), hS₀, h₀⟩ (fun _ q => step q) n
  have hseq : ∀ n, seq (n + 1) = step (seq n) := fun n => rfl
  set S : ℕ → ℝ := fun n => (seq n).1.1 with hSdef
  set F : ℕ → ℝ → X := fun n => (seq n).1.2 with hFdef
  have hSsucc : ∀ n, S (n + 1) = S n + H (⌈S n⌉₊ : ℝ) := fun n => by
    simp only [hSdef, hseq]; exact (hstep _).1
  have hFsucc : ∀ n, ∀ t ≤ S n - 1, F (n + 1) t = F n t := fun n t ht => by
    simp only [hFdef, hseq]; exact (hstep _).2 t ht
  have hmono : Monotone S := monotone_nat_of_le_succ fun n => by
    rw [hSsucc]; linarith [hH (⌈S n⌉₊ : ℝ)]
  -- consistency
  have hcons : ∀ n m, n ≤ m → ∀ t ≤ S n - 1, F m t = F n t := by
    intro n m hnm t ht
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hnm ih =>
      rw [hFsucc m t (ht.trans (by linarith [hmono hnm])), ih]
  -- `S n → ∞`
  have htend : Tendsto S atTop atTop := by
    refine hmono.tendsto_atTop_atTop_iff.2 fun K => ?_
    by_contra hK
    push Not at hK
    set N := ⌈K⌉₊
    have hne : (Finset.range (N + 1)).Nonempty := Finset.nonempty_range_add_one
    set m := (Finset.range (N + 1)).inf' hne (fun k => H (k : ℝ)) with hm
    have hm0 : 0 < m := (Finset.lt_inf'_iff hne).2 fun k _ => hH _
    have hstepm : ∀ n, S n + m ≤ S (n + 1) := fun n => by
      rw [hSsucc]
      have hk : ⌈S n⌉₊ ∈ Finset.range (N + 1) :=
        Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.ceil_mono (hK n).le))
      linarith [Finset.inf'_le (fun k : ℕ => H (k : ℝ)) hk]
    have hlin : ∀ n : ℕ, S 0 + n * m ≤ S n := fun n => by
      induction n with
      | zero => simp
      | succ n ih => push_cast; linarith [hstepm n]
    obtain ⟨n, hn⟩ := Archimedean.arch (K - S 0) hm0
    have := hlin n
    rw [nsmul_eq_mul] at hn
    linarith [hK n]
  have hex : ∀ t : ℝ, ∃ n, t ≤ S n - 1 := fun t =>
    ((htend.eventually_ge_atTop (t + 1)).exists).imp fun n hn => by linarith
  refine ⟨S, F, fun t => F (Nat.find (hex t)) t, hmono, htend, fun n => (seq n).2, ?_⟩
  intro n t ht
  exact (hcons _ n (Nat.find_min' (hex t) ht) t (Nat.find_spec (hex t))).symm

end CoulombCutoff
