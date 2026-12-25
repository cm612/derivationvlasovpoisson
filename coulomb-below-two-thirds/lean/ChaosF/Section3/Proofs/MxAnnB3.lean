module

public import ChaosF.Section3.Proofs.MxNum

/-! # Part F, Section 3: the internal forces against the line test, the exponents (FILE MxAnnB3, prefix `mxob_`)

* `mxob_num`: all terms together are at most `4 k H s² / h₀` for large `N`;
* `mxob_last`: the final linear step of `mxd_annB`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical

/-- A term of size `K L^p N^a Z` with `a < 0` is at most `Z`. -/
lemma mxob_abs (K : ℝ) (p : ℕ) (a : ℝ) (ha : a < 0) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ T Z : ℝ, 0 ≤ Z → T ≤ K * logScale N ^ p * sc a N * Z → T ≤ Z := by
  obtain ⟨N₀, h⟩ := mx_logabs K p a 0 ha
  refine ⟨N₀, fun N hN T Z hZ hT => ?_⟩
  have h1 := h N hN
  have h0 : sc 0 N = 1 := Real.rpow_zero _
  rw [h0] at h1
  exact hT.trans ((mul_le_mul_of_nonneg_right h1 hZ).trans_eq (one_mul Z))

/-- The exponent of the additional gain `J` of the restricted version, at its worst value `g = cStar`. -/
noncomputable def mxob_eJ (res : Bool) : ℝ := if res then (-(v2 cStar) * eP + 1 / 100000) / 2 else 0

/-- The exponent facts used by the three terms. -/
lemma mxob_exps (κ : Cls) (res : Bool) (hres : res = true → κ = .primary) :
    let el := mx_ehh κ - mx_ebb κ
    let b : ℝ := 739 / 1000 - 1
    -- main term
    eta + 100315 * eta / 2 + b / 2 + eW + 2 * el - (eH - mx_ehh κ) < 0 ∧
    eta + 100315 * eta / 2 + b / 2 + 2 * eW + 3 * el + mxob_eJ res - (eH - mx_ehh κ) < 0 ∧
    -- jumps
    100315 * eta + b + 2 * el - (eH - mx_ehh κ) < 0 ∧
    -- pairs
    100315 * eta + 2 * el + (-1 + eW - eH) / 2 < 0 ∧
    -- `k^{1/2} s ≤ W`
    100315 * eta / 2 + b / 2 - eW < 0 ∧
    -- `l0 hh ≤ 1`
    el + mx_ehh κ < 0 := by
  intro el b
  obtain ⟨-, -, -, -, -, -, -, -, -, h9, h10, h11, h12, h13⟩ := mx_exps κ
  refine ⟨by simp only [el, b]; linarith, ?_, by simp only [el, b]; linarith,
    by simp only [el]; linarith, by simp only [b]; norm_num [eta, eW], by simp only [el]; linarith⟩
  unfold mxob_eJ
  cases res
  · simp only [el, b, Bool.false_eq_true, ite_false]; linarith
  · have hκ := hres rfl
    subst hκ
    have hc : cStar ≤ EStar := by norm_num [cStar, EStar]
    have h := (mx_exps_res cStar le_rfl hc).1
    simp only [el, b, ite_true]; linarith

set_option maxHeartbeats 400000 in
/-- **The arithmetic**: main term, jumps and the two pair terms. -/
lemma mxob_num (CR Cl C2 C3 Cb Cx CE Cs CF : ℝ) (p m : ℕ) (hCR : 0 ≤ CR) (hCl : 0 ≤ Cl) (hC2 : 0 ≤ C2)
    (hC3 : 0 ≤ C3) (hCb : 0 ≤ Cb) (hCx : 0 ≤ Cx) (hCE : 0 ≤ CE) (hCs : 0 ≤ Cs) (hCF : 0 ≤ CF) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (κ : Cls) (res : Bool), (res = true → κ = .primary) →
      ∀ k s2 t J : ℝ, 1 ≤ k → k ≤ CR * sc (100315 * eta) N → 0 < s2 → s2 ≤ sc (739 / 1000 - 1) N →
      0 ≤ t → t ≤ 2 * sc eH N → 0 ≤ J → J ≤ 3 * sc (mxob_eJ res) N →
      ∀ Cnt l0 hh Zz : ℝ, Cnt = Cl * logScale N ^ p → l0 = sc (mx_ehh κ) N / sc (mx_ebb κ) N →
        hh = sc (mx_ehh κ) N → Zz = k * sc eH N * s2 / hh →
        sc eta N * (Cnt * s2 * l0 ^ 2 * (C2 + C3 * sc eW N * l0 * J)) *
            (k ^ (3 / 2 : ℝ) * sc eW N * Real.sqrt s2 + k ^ 2 * Real.sqrt s2 ^ 2)
          + Cs * (k ^ 2 * s2 * (C2 * Cnt * s2 * l0 ^ 2))
          + (Cs * ((2 * Cb + C3 * CE) * Cnt * s2 * l0 ^ 2 / hh) + 8 * (Cx * Cnt * s2 * l0 ^ 2 / hh)) *
              (CF * logScale N ^ m * k ^ 2 * Real.sqrt (charge N * sc eW N * t))
          ≤ 4 * Zz := by
  have main : ∀ (κ : Cls) (res : Bool), (res = true → κ = .primary) → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ k s2 t J : ℝ, 1 ≤ k → k ≤ CR * sc (100315 * eta) N → 0 < s2 → s2 ≤ sc (739 / 1000 - 1) N →
      0 ≤ t → t ≤ 2 * sc eH N → 0 ≤ J → J ≤ 3 * sc (mxob_eJ res) N →
      ∀ Cnt l0 hh Zz : ℝ, Cnt = Cl * logScale N ^ p → l0 = sc (mx_ehh κ) N / sc (mx_ebb κ) N →
        hh = sc (mx_ehh κ) N → Zz = k * sc eH N * s2 / hh →
        sc eta N * (Cnt * s2 * l0 ^ 2 * (C2 + C3 * sc eW N * l0 * J)) *
            (k ^ (3 / 2 : ℝ) * sc eW N * Real.sqrt s2 + k ^ 2 * Real.sqrt s2 ^ 2)
          + Cs * (k ^ 2 * s2 * (C2 * Cnt * s2 * l0 ^ 2))
          + (Cs * ((2 * Cb + C3 * CE) * Cnt * s2 * l0 ^ 2 / hh) + 8 * (Cx * Cnt * s2 * l0 ^ 2 / hh)) *
              (CF * logScale N ^ m * k ^ 2 * Real.sqrt (charge N * sc eW N * t))
          ≤ 4 * Zz := by
    intro κ res hres
    obtain ⟨x1, x2, x3, x4, x5, -⟩ := mxob_exps κ res hres
    set el := mx_ehh κ - mx_ebb κ with hel
    set b : ℝ := 739 / 1000 - 1 with hb
    set e1 := eta + 100315 * eta / 2 + b / 2 + eW + 2 * el - (eH - mx_ehh κ) with he1
    set e2 := eta + 100315 * eta / 2 + b / 2 + 2 * eW + 3 * el + mxob_eJ res - (eH - mx_ehh κ) with he2
    set e3 := 100315 * eta + b + 2 * el - (eH - mx_ehh κ) with he3
    set e4 := 100315 * eta + 2 * el + (-1 + eW - eH) / 2 with he4
    set r : ℝ := Real.sqrt CR with hr
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    obtain ⟨N1, h1⟩ := mxob_abs (2 * r * Cl * C2) p e1 x1
    obtain ⟨N2, h2⟩ := mxob_abs (6 * r * Cl * C3) p e2 x2
    obtain ⟨N3, h3⟩ := mxob_abs (Cs * C2 * Cl * CR) p e3 x3
    obtain ⟨N4, h4⟩ := mxob_abs ((Cs * (2 * Cb + C3 * CE) + 8 * Cx) * Cl * CF * CR * 2) (p + m) e4 x4
    obtain ⟨N5, h5⟩ := mx_absorb r (100315 * eta / 2 + b / 2) eW (by linarith)
    refine ⟨max (max (max N1 N2) (max N3 N4)) N5, fun N hN hN2 k s2 t J hk1 hk hs20 hs2 ht0 ht hJ0 hJ
      Cnt l0 hh Zz eCnt el0 ehh eZz => ?_⟩
    simp only [max_le_iff] at hN
    obtain ⟨⟨⟨hN1', hN2'⟩, hN3', hN4'⟩, hN5'⟩ := hN
    have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hL0 : 0 ≤ logScale N :=
      Real.log_nonneg (by
        have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
        linarith)
    have hsc : ∀ a : ℝ, 0 < sc a N := fun a => mx_sc_pos a N hNp
    have hadd : ∀ a c : ℝ, sc a N * sc c N = sc (a + c) N := fun a c => mx_sc_add a c N hNp
    have hk0 : 0 < k := lt_of_lt_of_le one_pos hk1
    have hhh : 0 < hh := by rw [ehh]; exact hsc _
    have hl : l0 = sc el N := by rw [el0, hel, mx_sc_sub _ _ N hNp]
    have hl0 : 0 < l0 := by rw [hl]; exact hsc _
    have hCnt : 0 ≤ Cnt := by rw [eCnt]; exact mul_nonneg hCl (pow_nonneg hL0 p)
    have hZ0 : 0 ≤ Zz := by
      rw [eZz]; exact div_nonneg (mul_nonneg (mul_nonneg hk0.le (hsc _).le) hs20.le) hhh.le
    have hZ : Zz = k * s2 * sc (eH - mx_ehh κ) N := by
      rw [eZz, ehh, mx_sc_sub _ _ N hNp]; ring
    set W := sc eW N with hW
    have hW0 : 0 < W := hsc _
    set s := Real.sqrt s2 with hs
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hsle : s ≤ sc (b / 2) N := by
      rw [hs]
      refine Real.sqrt_le_iff.2 ⟨(hsc _).le, ?_⟩
      rw [sq, hadd, show b / 2 + b / 2 = b by ring]
      exact hs2
    have hsk : Real.sqrt k ≤ r * sc (100315 * eta / 2) N := by
      refine Real.sqrt_le_iff.2 ⟨mul_nonneg hr0 (hsc _).le, ?_⟩
      rw [mul_pow, hr, Real.sq_sqrt hCR, sq (sc _ N), hadd,
        show 100315 * eta / 2 + 100315 * eta / 2 = 100315 * eta by ring]
      exact hk
    have hk32 : k ^ (3 / 2 : ℝ) = k * Real.sqrt k := by
      rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hk0, Real.rpow_one]
    have hkk : k = Real.sqrt k * Real.sqrt k := (Real.mul_self_sqrt hk0.le).symm
    have hsks : Real.sqrt k * s ≤ W := by
      refine (mul_le_mul hsk hsle hs0 (mul_nonneg hr0 (hsc _).le)).trans ?_
      rw [mul_assoc, hadd]
      exact h5 N hN5'
    have hgain : k ^ (3 / 2 : ℝ) * W * s + k ^ 2 * s ^ 2 ≤ 2 * (k * Real.sqrt k * W * s) := by
      have h : k ^ 2 * s ^ 2 ≤ k * Real.sqrt k * W * s := by
        have e : k ^ 2 * s ^ 2 = (k * Real.sqrt k * s) * (Real.sqrt k * s) := by
          have : k ^ 2 = k * (Real.sqrt k * Real.sqrt k) := by rw [← hkk, sq]
          rw [this]; ring
        rw [e]
        refine (mul_le_mul_of_nonneg_left hsks (by positivity)).trans_eq (by ring)
      rw [hk32]; linarith
    -- main term
    have T1 : sc eta N * (Cnt * s2 * l0 ^ 2 * (C2 + C3 * W * l0 * J)) *
          (k ^ (3 / 2 : ℝ) * W * s + k ^ 2 * s ^ 2) ≤
        sc eta N * (Cnt * s2 * l0 ^ 2 * C2) * (2 * (k * (r * sc (100315 * eta / 2) N) * W * sc (b / 2) N)) +
        sc eta N * (Cnt * s2 * l0 ^ 2 * (C3 * W * l0 * (3 * sc (mxob_eJ res) N))) *
          (2 * (k * (r * sc (100315 * eta / 2) N) * W * sc (b / 2) N)) := by
      have hA : 0 ≤ Cnt * s2 * l0 ^ 2 := mul_nonneg (mul_nonneg hCnt hs20.le) (sq_nonneg _)
      have hsc1 := (hsc eta).le
      have hsc2 := (hsc (100315 * eta / 2)).le
      have hsc3 := (hsc (b / 2)).le
      have hsc4 := (hsc (mxob_eJ res)).le
      have hg : k ^ (3 / 2 : ℝ) * W * s + k ^ 2 * s ^ 2 ≤
          2 * (k * (r * sc (100315 * eta / 2) N) * W * sc (b / 2) N) := by
        refine hgain.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
        exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsk hk0.le) hW0.le)
          hsle hs0 (by positivity)
      have hfac : C2 + C3 * W * l0 * J ≤ C2 + C3 * W * l0 * (3 * sc (mxob_eJ res) N) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hJ (by positivity))
      refine (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfac hA) hsc1) hg
        (by positivity) (by positivity)).trans (le_of_eq (by ring))
    have T1a : sc eta N * (Cnt * s2 * l0 ^ 2 * C2) *
        (2 * (k * (r * sc (100315 * eta / 2) N) * W * sc (b / 2) N)) ≤ Zz := by
      refine h1 N hN1' _ _ hZ0 (le_of_eq ?_)
      have e : sc e1 N * sc (eH - mx_ehh κ) N =
          sc eta N * sc (100315 * eta / 2) N * sc (b / 2) N * W * (l0 * l0) := by
        rw [hW, hl, hadd, hadd, hadd, hadd, hadd, hadd, he1]; congr 1; ring
      rw [hZ, eCnt]
      rw [show 2 * r * Cl * C2 * logScale N ^ p * sc e1 N * (k * s2 * sc (eH - mx_ehh κ) N) =
        2 * r * Cl * C2 * logScale N ^ p * (k * s2) * (sc e1 N * sc (eH - mx_ehh κ) N) by ring, e]
      ring
    have T1b : sc eta N * (Cnt * s2 * l0 ^ 2 * (C3 * W * l0 * (3 * sc (mxob_eJ res) N))) *
        (2 * (k * (r * sc (100315 * eta / 2) N) * W * sc (b / 2) N)) ≤ Zz := by
      refine h2 N hN2' _ _ hZ0 (le_of_eq ?_)
      have e : sc e2 N * sc (eH - mx_ehh κ) N =
          sc eta N * sc (100315 * eta / 2) N * sc (b / 2) N * (W * W) * (l0 * l0 * l0) *
            sc (mxob_eJ res) N := by
        rw [hW, hl, hadd, hadd, hadd, hadd, hadd, hadd, hadd, hadd, hadd, he2]; congr 1; ring
      rw [hZ, eCnt]
      rw [show 6 * r * Cl * C3 * logScale N ^ p * sc e2 N * (k * s2 * sc (eH - mx_ehh κ) N) =
        6 * r * Cl * C3 * logScale N ^ p * (k * s2) * (sc e2 N * sc (eH - mx_ehh κ) N) by ring, e]
      ring
    -- jumps
    have T2 : Cs * (k ^ 2 * s2 * (C2 * Cnt * s2 * l0 ^ 2)) ≤ Zz := by
      refine h3 N hN3' _ _ hZ0 ?_
      have e : sc e3 N * sc (eH - mx_ehh κ) N = sc (100315 * eta) N * sc b N * (l0 * l0) := by
        rw [hl, hadd, hadd, hadd, hadd, he3]; congr 1; ring
      have hks : k * s2 ≤ CR * sc (100315 * eta) N * sc b N :=
        mul_le_mul hk hs2 hs20.le (mul_nonneg hCR (hsc _).le)
      have eL : Cs * (k ^ 2 * s2 * (C2 * Cnt * s2 * l0 ^ 2)) =
          (Cs * C2 * Cnt * (k * s2) * l0 ^ 2) * (k * s2) := by ring
      have eR : Cs * C2 * Cl * CR * logScale N ^ p * sc e3 N * Zz =
          (Cs * C2 * Cnt * (CR * sc (100315 * eta) N * sc b N) * l0 ^ 2) * (k * s2) := by
        rw [hZ, eCnt]
        rw [show Cs * C2 * Cl * CR * logScale N ^ p * sc e3 N * (k * s2 * sc (eH - mx_ehh κ) N) =
          Cs * C2 * Cl * CR * logScale N ^ p * (k * s2) * (sc e3 N * sc (eH - mx_ehh κ) N) by ring, e]
        ring
      rw [eL, eR]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hk0.le hs20.le)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hks
        (mul_nonneg (mul_nonneg hCs hC2) hCnt)) (sq_nonneg _)
    -- pairs
    have T3 : (Cs * ((2 * Cb + C3 * CE) * Cnt * s2 * l0 ^ 2 / hh) + 8 * (Cx * Cnt * s2 * l0 ^ 2 / hh)) *
          (CF * logScale N ^ m * k ^ 2 * Real.sqrt (charge N * W * t)) ≤ Zz := by
      set A := Cs * (2 * Cb + C3 * CE) + 8 * Cx with hA
      have hA0 : 0 ≤ A := by
        rw [hA]; exact add_nonneg (mul_nonneg hCs (add_nonneg (by linarith) (mul_nonneg hC3 hCE))) (by linarith)
      set q := sc ((-1 + eW + eH) / 2) N with hq
      have hsq : Real.sqrt (charge N * W * t) ≤ 2 * q := by
        refine Real.sqrt_le_iff.2 ⟨mul_nonneg zero_le_two (hsc _).le, ?_⟩
        have ec : charge N = sc (-1) N := by
          unfold charge sc; rw [Real.rpow_neg_one]
        have eq2 : q * q = sc (-1) N * W * sc eH N := by
          rw [hq, hW, hadd, hadd, hadd]; congr 1; ring
        rw [ec, mul_pow, sq q, eq2]
        have h0 : 0 ≤ sc (-1) N * W := mul_nonneg (hsc _).le hW0.le
        refine (mul_le_mul_of_nonneg_left ht h0).trans ?_
        have : 0 ≤ sc (-1) N * W * sc eH N := mul_nonneg h0 (hsc _).le
        nlinarith
      refine h4 N hN4' _ _ hZ0 ?_
      have e : sc e4 N * sc eH N = sc (100315 * eta) N * (l0 * l0) * q := by
        rw [hq, hl, hadd, hadd, hadd, hadd, he4]; congr 1; ring
      have eL : (Cs * ((2 * Cb + C3 * CE) * Cnt * s2 * l0 ^ 2 / hh) + 8 * (Cx * Cnt * s2 * l0 ^ 2 / hh)) *
            (CF * logScale N ^ m * k ^ 2 * Real.sqrt (charge N * W * t)) =
          (A * Cnt * CF * logScale N ^ m * l0 ^ 2 * (k * s2 / hh)) * (k * Real.sqrt (charge N * W * t)) := by
        rw [hA]; ring
      have eR : A * Cl * CF * CR * 2 * logScale N ^ (p + m) * sc e4 N * Zz =
          (A * Cnt * CF * logScale N ^ m * l0 ^ 2 * (k * s2 / hh)) *
            ((CR * sc (100315 * eta) N) * (2 * q)) := by
        rw [eZz, eCnt, pow_add]
        rw [show A * Cl * CF * CR * 2 * (logScale N ^ p * logScale N ^ m) * sc e4 N * (k * sc eH N * s2 / hh) =
          A * Cl * CF * CR * 2 * (logScale N ^ p * logScale N ^ m) * (k * s2 / hh) * (sc e4 N * sc eH N) by ring, e]
        ring
      rw [eL, eR]
      refine mul_le_mul_of_nonneg_left (mul_le_mul hk hsq (Real.sqrt_nonneg _) (mul_nonneg hCR (hsc _).le)) ?_
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hA0 hCnt) hCF) (pow_nonneg hL0 m))
        (sq_nonneg _)) (div_nonneg (mul_nonneg hk0.le hs20.le) hhh.le)
    have T1' := T1.trans (add_le_add T1a T1b)
    exact (add_le_add (add_le_add T1' T2) T3).trans (le_of_eq (by ring))
  obtain ⟨M1, m1⟩ := main .primary false (by simp)
  obtain ⟨M2, m2⟩ := main .medium false (by simp)
  obtain ⟨M3, m3⟩ := main .secondary false (by simp)
  obtain ⟨M4, m4⟩ := main .primary true (by simp)
  refine ⟨max (max M1 M2) (max M3 M4), fun N hN hN2 κ res hres => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hN
  cases res
  · cases κ
    · exact m1 N h1 hN2
    · exact m2 N h2 hN2
    · exact m3 N h3 hN2
  · have := hres rfl
    subst this
    exact m4 N h4 hN2

/-- The last step, with all the quantities as atoms. -/
lemma mxob_last {a b c d e f g h i Z Zz : ℝ} (h1 : a + b + c ≤ 4 * Zz) (h2 : d ≤ c) (h3 : -Z ≤ e) (h4 : e ≤ f)
    (h5 : -g ≤ h) (h6 : h + f = i) (h7 : i = a + b + d) : -g - Z ≤ 4 * Zz := by
  linarith

end ChaosF.Proofs
