module

public import VPFPChaos.Tracking.Interface.H3
public import VPFPChaos.Tracking.Support.SupportProjectionClosed

/-!
# P3 support: the H3 projection conjunct under a finite weighted moment

Using the support library of member m1 (`trkSupport_trkH3_projection_Y`), this file
proves the projection conjunct of the H3 interface for every constant `C ≥ 1`,
conditional on the explicit finiteness of the weighted `ENNReal` moment at `(k+j)`
(the bridge between the real Bochner `trkH3_Y` and the `ENNReal` moment is also
available as `trkSupport_trkH3_Y_ofReal_eq` and
`trkSupport_trkH3_Y_eq_zero_of_lintegral_eq_top`).  The projection predicate itself is
unchanged by P3 (P1 already added the `Measurable (Function.uncurry Φ)` antecedent).
-/

@[expose] public section

namespace VPFPChaos.Tracking.Interface

open CoulombCutoff MeasureTheory Set
open VPFPChaos.Tracking.Support
open scoped NNReal ENNReal

/-- Under `N ≥ 2`, `q = ⌈log(e+N)⌉` satisfies `2 ≤ q`. -/
lemma trkP3_q_ge_two {N q : ℕ} (hN : 2 ≤ N) (hq : q = trkH3_q N) : 2 ≤ q := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hN)
  have hlog : (1 : ℝ) < Real.log (Real.exp 1 + (N : ℝ)) := by
    have hNge : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hlt : Real.exp 1 < Real.exp 1 + (N : ℝ) := by linarith [Real.exp_pos 1]
    have h := Real.log_lt_log (Real.exp_pos 1) hlt
    rwa [Real.log_exp 1] at h
  have hle : Real.log (Real.exp 1 + (N : ℝ)) ≤
      (Nat.ceil (Real.log (Real.exp 1 + (N : ℝ))) : ℝ) := Nat.le_ceil _
  have h1 : (1 : ℝ) < (Nat.ceil (Real.log (Real.exp 1 + (N : ℝ))) : ℝ) :=
    lt_of_lt_of_le hlog hle
  have h2 : 1 < Nat.ceil (Real.log (Real.exp 1 + (N : ℝ))) := by exact_mod_cast h1
  have hq' : Interface.trkH3_q N = Nat.ceil (Real.log (Real.exp 1 + (N : ℝ))) := rfl
  rw [hq, hq']
  omega

set_option maxHeartbeats 800000 in
/-- **H3 projection conjunct** (with constant `C ≥ 1`) for `q = trkH3_q N`, under the
explicit finiteness of the weighted `ENNReal` moment at `(k+j)`. -/
theorem trkP3_H3_projection_of_finite
    {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ)
    {m : ℝ} {N : ℕ} (hN : 2 ≤ N) {b M0 T : ℝ} {E : ℝ → Pos → Pos}
    {n : ℕ} {k : ℕ} (hk : k ≤ n) {j : ℕ} (hkj : k + j ≤ n)
    {q : ℕ} (hqeq : q = trkH3_q N) {α : ℝ} {u : ℝ → Phase → ℝ}
    {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {Z : Config n × Noise n → ℝ → Config n}
    {lam : ℝ → ℝ} {t s : ℝ}
    (hlam : trkH4_lamODE lam T) (ht : t ∈ Icc (0 : ℝ) T) (hs : s ∈ Icc (0 : ℝ) t)
    (C : ℝ) (hC : 1 ≤ C)
    (hfin : (∫⁻ w : Fin (k + j) → Phase,
        ENNReal.ofReal ((Real.exp (lam s * trkH3_Hk φ N (k + j) w) *
          trkH3_hdens φ m N b M0 T E (k + j) hkj α u Gfun mfun
            fIn W Z t s w) ^ q *
          trkH3_Wcal m q (k + j) w)
        ∂(volume : Measure (Fin (k + j) → Phase))) ≠ ⊤)
    (Φ : (Fin k → Phase) → (Fin j → Phase) → ℝ) :
    trkH3_projection φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s C j hkj Φ := by
  have hq2 : 2 ≤ q := trkP3_q_ge_two hN hqeq
  have hqpos : 0 < q := by omega
  intro hΦ hΦm
  have hmain := trkSupport_trkH3_projection_Y (φ := φ) (m := m) (N := N) (b := b)
    (M0 := M0) (T := T) (E := E) (n := n) (k := k) (hk := hk) (j := j) (hkj := hkj)
    (q := q) (hq2 := hq2) (hq := hqpos) (α := α) (u := u) (Gfun := Gfun)
    (mfun := mfun) (fIn := fIn) (W := W) (Z := Z) (lam := lam) (t := t) (s := s)
    hφ hN hlam ht hs hΦ hΦm hfin
  have hYnn : 0 ≤ trkH3_Y φ m N b M0 T E (k + j) hkj q α u Gfun mfun
      fIn W Z lam t s :=
    trkSupport_trkH3_Y_nonneg φ m N b M0 T E (k + j) hkj q α u Gfun mfun
      fIn W Z lam t s
  have hCY : ENNReal.ofReal (trkH3_Y φ m N b M0 T E (k + j) hkj q α u Gfun mfun
        fIn W Z lam t s) ≤
      ENNReal.ofReal (C * trkH3_Y φ m N b M0 T E (k + j) hkj q α u Gfun mfun
        fIn W Z lam t s) := by
    apply ENNReal.ofReal_le_ofReal
    exact le_mul_of_one_le_left hYnn hC
  refine hmain.trans ?_
  gcongr

end VPFPChaos.Tracking.Interface
