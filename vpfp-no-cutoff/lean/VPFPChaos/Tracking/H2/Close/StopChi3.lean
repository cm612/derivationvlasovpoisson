module

public import VPFPChaos.Tracking.H2.Close.StopChi2

/-!
# H2 closing, step B6: the chi identity `t < τ ↔ ofReal t < ζ` for `t ∈ [0,T]`

Before the stop the true solution equals the regularised path, so the stop is read on the true
solution; at an attained stop `a`, `Z a = R a` by continuity. Three cases: failed initial
restriction (`τ = ζ = 0`), no bad time in `[0,T]` (`τ = T+1`), attained stop (`τ = ζ`).
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2.Close

open CoulombCutoff MeasureTheory Set Filter Classical
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X2
open VPFPChaos.Dynkin

/-- At time `0` the true solution starts at `z0`, as the regularised path does. -/
lemma trkH2c_Z0_eq {N n : ℕ} {ν T : ℝ} {z0 : Config n} {w : Noise n} {Z : ℝ → Config n}
    (hsol : trkH2_IsSolN N ν T z0 w Z) (hw0 : ∀ i, noiseAt (w i) 0 = 0) (hT : 0 ≤ T) (i : Fin n) :
    Z 0 i = z0 i := by
  have hp := hsol.position 0 ⟨le_rfl, hT⟩ i
  have hv := hsol.velocity 0 ⟨le_rfl, hT⟩ i
  simp only [intervalIntegral.integral_same, add_zero, hw0 i, smul_zero] at hp hv
  exact Prod.ext hp hv

/-- At an attained stop `a ≤ T` (with `ζ = ↑a`), the true solution equals the regularised path. -/
lemma trkH2c_eq_at_stop {φ : Pos → ℝ} {m b M0 T : ℝ} {E : ℝ → Pos → Pos} {N' n : ℕ}
    (hN0 : 0 < N') (hn : 0 < n) {ν : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    {z0 : Config n} {w : Noise n} {Z : ℝ → Config n}
    (hsol : trkH2_IsSolN N' ν T z0 w Z) (hw0 : ∀ i, noiseAt (w i) 0 = 0)
    (hinit : trkH2_initOK N' M0 (fun i : Fin n => (z0 i).1))
    {a : ℝ≥0} (haT : (a : ℝ) ≤ T)
    (hζa : trkH2c_zeta φ m N' b M0 T E (trkH2c_I N' n hN0 hn ν hν) n
      ((N' : ℝ) ^ (-4 : ℝ)) (z0, w) = (a : ℝ≥0∞)) :
    Z a = trkH2c_R N' n hN0 hn ν hν ((N' : ℝ) ^ (-4 : ℝ)) z0 w a := by
  have hρ : (0 : ℝ) < (N' : ℝ) ^ (-4 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hN0) _
  have hL := forceReg_lipschitz (N := n) (trkH2c_I N' n hN0 hn ν hν) hρ
  obtain ⟨L, hLip⟩ := hL
  have hcontR : Continuous (trkH2c_R N' n hN0 hn ν hν ((N' : ℝ) ^ (-4 : ℝ)) z0 w) :=
    regSol_continuous hLip _ w z0
  have hpre : ∀ r : ℝ, 0 ≤ r → r < a → Z r = trkH2c_R N' n hN0 hn ν hν
      ((N' : ℝ) ^ (-4 : ℝ)) z0 w r := by
    intro r hr hra
    have hrT : r ∈ Icc (0 : ℝ) T := ⟨hr, hra.le.trans haT⟩
    refine trkH2c_eq_regSol hN0 hn hν hρ z0 w hsol hw0 hrT ?_
    intro r' hr' i j hij
    have hlt : ENNReal.ofReal r' < trkH2c_zeta φ m N' b M0 T E (trkH2c_I N' n hN0 hn ν hν) n
        ((N' : ℝ) ^ (-4 : ℝ)) (z0, w) := by
      rw [hζa, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr'.1]
      exact hr'.2.trans_lt hra
    exact trkH2c_sep_of_not_bad (trkH2c_notBad_of_lt hN0 hn hν z0 w hinit hr'.1 hlt) i j hij
  by_cases h0 : (a : ℝ) = 0
  · rw [h0]
    unfold trkH2c_R
    rw [regSol_zero hLip]
    funext i
    exact trkH2c_Z0_eq hsol hw0 hT i
  · have hne : (0 : ℝ) ≠ a := fun h => h0 h.symm
    have hEq : EqOn Z (trkH2c_R N' n hN0 hn ν hν ((N' : ℝ) ^ (-4 : ℝ)) z0 w) (Ico 0 (a : ℝ)) :=
      fun r hr => hpre r hr.1 hr.2
    have hZc : ContinuousOn Z (Icc 0 (a : ℝ)) := hsol.continuousOn.mono (Icc_subset_Icc le_rfl haT)
    have hRc : ContinuousOn (trkH2c_R N' n hN0 hn ν hν ((N' : ℝ) ^ (-4 : ℝ)) z0 w)
        (Icc 0 (a : ℝ)) := hcontR.continuousOn
    have hEq' := Set.EqOn.of_subset_closure hEq hZc hRc Ico_subset_Icc_self
      (fun x hx => by rw [closure_Ico hne]; exact hx)
    exact hEq' ⟨a.2, le_rfl⟩

/-- Before the stop, the true solution is not in the bad set (for every `s ∈ [0,T]` with
`ofReal s < ζ`). -/
lemma trkH2c_not_bad_true {φ : Pos → ℝ} {m b M0 T : ℝ} {N : ℕ} {E : ℝ → Pos → Pos}
    (hN0 : 0 < N) (hN : 1 ≤ N) {n : ℕ} (hn : 0 < n) {ν : ℝ} (hν : 0 < ν)
    (z0 : Config n) (w : Noise n) {Z : ℝ → Config n}
    (hsol : trkH2_IsSolN N ν T z0 w Z) (hw0 : ∀ i, noiseAt (w i) 0 = 0)
    (hinit : trkH2_initOK N M0 (fun i : Fin n => (z0 i).1))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T)
    (hlt : ENNReal.ofReal s < trkH2c_zeta φ m N b M0 T E (trkH2c_I N n hN0 hn ν hν) n
      ((N : ℝ) ^ (-4 : ℝ)) (z0, w)) :
    ¬ trkH2_bad φ m N b E Z s := by
  have hρ : (0 : ℝ) < (N : ℝ) ^ (-4 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hN0) _
  have hsep : ∀ r ∈ Icc (0 : ℝ) s, ∀ i j : Fin n, i ≠ j →
      (N : ℝ) ^ (-4 : ℝ) < ‖(trkH2c_R N n hN0 hn ν hν ((N : ℝ) ^ (-4 : ℝ)) z0 w r i).1
        - (trkH2c_R N n hN0 hn ν hν ((N : ℝ) ^ (-4 : ℝ)) z0 w r j).1‖ := by
    intro r hr i j hij
    exact trkH2c_sep_of_not_bad (trkH2c_notBad_of_lt hN0 hn hν z0 w hinit hr.1
      (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hr.2) hlt)) i j hij
  have hZs : Z s = trkH2c_R N n hN0 hn ν hν ((N : ℝ) ^ (-4 : ℝ)) z0 w s :=
    trkH2c_eq_regSol hN0 hn hν hρ z0 w hsol hw0 hs hsep
  intro hb
  rw [trkH2c_bad_iff_badAt hs hZs] at hb
  exact trkH2c_notBad_of_lt hN0 hn hν z0 w hinit hs.1 hlt hb

/-- **Chi identity.** For `t ∈ [0,T]`: `t < τ(Z)` iff `ofReal t < ζ`, for a.e.-good solutions. -/
theorem trkH2c_chi_iff {φ : Pos → ℝ} (hφ : trkH2_Mollifier φ) {m b M0 T : ℝ} {N : ℕ}
    (hN : 1 ≤ N) {E : ℝ → Pos → Pos}
    (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    {n : ℕ} (hN0 : 0 < N) (hn : 0 < n) {ν : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    {z0 : Config n} {w : Noise n} {Z : ℝ → Config n}
    (hsol : trkH2_IsSolN N ν T z0 w Z) (hw0 : ∀ i, noiseAt (w i) 0 = 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    t < trkH2_tau φ m N b M0 T E Z ↔
      ENNReal.ofReal t < trkH2c_zeta φ m N b M0 T E (trkH2c_I N n hN0 hn ν hν) n
        ((N : ℝ) ^ (-4 : ℝ)) (z0, w) := by
  have hstart : ∀ i, (Z 0 i).1 = (z0 i).1 := fun i => by
    rw [trkH2c_Z0_eq hsol hw0 hT i]
  have hinit_iff : trkH2_initOK N M0 (fun i : Fin n => (Z 0 i).1) ↔
      trkH2_initOK N M0 (fun i : Fin n => (z0 i).1) := by
    simp only [hstart]
  by_cases hinit : trkH2_initOK N M0 (fun i : Fin n => (z0 i).1)
  · have hinitZ : trkH2_initOK N M0 (fun i : Fin n => (Z 0 i).1) := hinit_iff.2 hinit
    by_cases hbig : ENNReal.ofReal T < trkH2c_zeta φ m N b M0 T E
        (trkH2c_I N n hN0 hn ν hν) n ((N : ℝ) ^ (-4 : ℝ)) (z0, w)
    · have hnot : ¬ {s : ℝ | 0 ≤ s ∧ s ≤ T ∧ trkH2_bad φ m N b E Z s}.Nonempty := by
        rintro ⟨s, hs0, hsT, hbad⟩
        exact trkH2c_not_bad_true hN0 hN hn hν z0 w hsol hw0 hinit ⟨hs0, hsT⟩
          (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hsT) hbig) hbad
      have htau : trkH2_tau φ m N b M0 T E Z = T + 1 := by
        unfold trkH2_tau
        rw [if_neg (not_not.2 hinitZ), dif_neg hnot]
      rw [htau]
      constructor
      · intro _
        exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ht.2) hbig
      · intro _
        linarith [ht.2]
    · push_neg at hbig
      obtain ⟨a, hζa, haT, hbada⟩ := trkH2c_attained hφ hN hT hE hN0 hn hν z0 w hinit hbig
      have hZa := trkH2c_eq_at_stop (φ := φ) (m := m) (b := b) (M0 := M0) (T := T) (E := E) (N' := N)
        hN0 hn hν hT hsol hw0 hinit haT hζa
      have hbadZ : trkH2_bad φ m N b E Z (a : ℝ) :=
        (trkH2c_bad_iff_badAt ⟨a.2, haT⟩ hZa).2 hbada
      have hleast : IsLeast {s : ℝ | 0 ≤ s ∧ s ≤ T ∧ trkH2_bad φ m N b E Z s} (a : ℝ) := by
        refine ⟨⟨a.2, haT, hbadZ⟩, fun s hs => ?_⟩
        obtain ⟨hs0, hsT, hsbad⟩ := hs
        by_contra hlt
        push_neg at hlt
        have hlt' : ENNReal.ofReal s < trkH2c_zeta φ m N b M0 T E
            (trkH2c_I N n hN0 hn ν hν) n ((N : ℝ) ^ (-4 : ℝ)) (z0, w) := by
          rw [hζa, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs0]
          exact hlt
        exact trkH2c_not_bad_true hN0 hN hn hν z0 w hsol hw0 hinit ⟨hs0, hsT⟩ hlt' hsbad
      have htau : trkH2_tau φ m N b M0 T E Z = (a : ℝ) := by
        unfold trkH2_tau
        rw [if_neg (not_not.2 hinitZ), dif_pos ⟨(a : ℝ), ⟨a.2, haT, hbadZ⟩⟩, hleast.csInf_eq]
      rw [htau, hζa, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff']
      constructor
      · intro h
        exact ⟨h, lt_of_le_of_lt ht.1 h⟩
      · intro h
        exact h.1
  · have hc : ¬ trkH2_initOK N M0 (fun i : Fin n => (Z 0 i).1) := fun h => hinit (hinit_iff.1 h)
    have hζ0 : trkH2c_zeta φ m N b M0 T E (trkH2c_I N n hN0 hn ν hν) n
        ((N : ℝ) ^ (-4 : ℝ)) (z0, w) = 0 := by
      apply le_antisymm ?_ zero_le
      have hmem : trkH2c_Zc (trkH2c_I N n hN0 hn ν hν) n ((N : ℝ) ^ (-4 : ℝ)) 0 (z0, w) ∈
          trkH2c_Sset φ m N b M0 T E n z0 := by
        unfold trkH2c_Sset
        rw [if_neg hinit]
        exact Set.mem_univ _
      unfold trkH2c_zeta
      exact (iInf₂_le (0 : ℝ≥0) hmem).trans_eq (by simp)
    have htau0 : trkH2_tau φ m N b M0 T E Z = 0 := by
      unfold trkH2_tau
      rw [if_pos hc]
    rw [htau0, hζ0]
    constructor
    · intro h
      exact absurd h (not_lt.2 ht.1)
    · intro h
      simp at h

end VPFPChaos.Tracking.H2.Close
