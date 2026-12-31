module

public import RieszChaos.ProofsB.MaxwellLayer.MxwDefs
public import RieszChaos.ProofsB.MaxwellLayer.MxuG

/-! # The gliding hump for symbols: assembly -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

/-- A weighted series of symbols splits after any index into a finite sum and a shifted series. -/
lemma mxu_ser_split (w : ℕ → ℝ) (b : ℕ → ℝ → Phase → Pos) (n : ℕ)
    (hsum : ∀ s z, Summable (fun i => w i • b i s z)) :
    mxuSer w b = ∑ i ∈ Finset.range n, w i • b i + mxuSer (fun i => w (i + n)) (fun i => b (i + n)) := by
  funext s z
  simp only [mxuSer, Finset.sum_apply, Pi.add_apply, Pi.smul_apply]
  exact ((hsum s z).sum_add_tsum_nat_add n).symm

/-- A weighted series whose weights vanish from index `n` on is a finite sum. -/
lemma mxu_ser_fin (w : ℕ → ℝ) (b : ℕ → ℝ → Phase → Pos) (n : ℕ)
    (hw : ∀ i, n ≤ i → w i = 0) :
    mxuSer w b = ∑ i ∈ Finset.range n, w i • b i := by
  funext s z
  simp only [mxuSer, Finset.sum_apply, Pi.smul_apply]
  rw [tsum_eq_sum]
  intro i hi
  have hni : n ≤ i := by simpa using hi
  simp [hw i hni]

/-- The terms of a weighted series of symbols with order-zero bounds are summable pointwise. -/
lemma mxu_ser_summable {T : ℝ} {k : ℕ → ℕ} {D : ℕ → ℝ} {q : ℝ} (hq : 0 ≤ q) (hD0 : 0 ≤ D 0)
    {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) (hs : Summable w) {b : ℕ → ℝ → Phase → Pos}
    (hb : ∀ i, MxuAdm T (b i) ∧ MxuBd T k D q (b i)) (s : ℝ) (z : Phase) :
    Summable (fun i => w i • b i s z) := by
  have hbd : ∀ i, ‖b i s z‖ ≤ q * (D 0 * japaneseBracket z ^ k 0) := by
    intro i
    by_cases hI : s ∈ profileTimeInterval T
    · have h0 := (hb i).2.2 0 s hI z
      rwa [norm_iteratedFDeriv_zero] at h0
    · rw [(hb i).1.2 s hI]
      simp only [Pi.zero_apply, norm_zero]
      exact mul_nonneg hq (mul_nonneg hD0 (pow_nonneg (mxu_br_nonneg z) _))
  refine Summable.of_norm_bounded (hs.mul_right (q * (D 0 * japaneseBracket z ^ k 0))) fun i => ?_
  rw [norm_smul, Real.norm_of_nonneg (hw i)]
  exact mul_le_mul_of_nonneg_left (hbd i) (hw i)

/-- A nonzero order-zero bound with constant one forces the weight to be nonnegative. -/
lemma mxu_bd_q_nonneg {T : ℝ} {k : ℕ → ℕ} {D : ℕ → ℝ} {q : ℝ} {x : ℝ → Phase → Pos}
    (hT : 0 < T) (hD : 1 ≤ D 0) (hx : MxuBd T k D q x) : 0 ≤ q := by
  by_contra hq
  have hq' : q < 0 := not_le.1 hq
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := by
    unfold profileTimeInterval
    exact ⟨le_rfl, by linarith⟩
  obtain ⟨-, hxb⟩ := hx
  have hh := hxb 0 0 h0 0
  rw [norm_iteratedFDeriv_zero] at hh
  have hb00 : japaneseBracket (0 : Phase) = 1 := by
    simp [japaneseBracket, phaseNormSq]
  simp only [hb00, one_pow, mul_one] at hh
  nlinarith [norm_nonneg (x 0 0), mul_nonneg (sub_nonneg.2 hD) (neg_nonneg.2 hq'.le)]

/-- The gliding hump: the uniform bound `StepUniform` follows from the five properties of the note. -/
theorem mxu_uniform_of (h1 : MxuGoodAdd) (h2 : MxuGoodSmul) (h3 : MxuGoodCrude)
    (h4 : MxuGoodFixed) (h5 : MxuSeriesAdm) : StepUniform := by
  intro T f hP hSI a ha S hS ε hε
  by_contra hcon
  have hgood : ∀ C : ℝ, 0 ≤ C → ∃ᶠ N in atTop, ¬ Good T f ε (S N) (a N) C := by
    intro c0 hc0
    by_contra h
    exact hcon ⟨c0, hc0, (Filter.not_frequently.1 h).mono fun N hN => not_not.1 hN⟩
  have hT : 0 < T := hP.hT
  choose k C hC0 hCb using ha.bound
  obtain ⟨D, hD1, hD⟩ : ∃ D : ℕ → ℝ, (∀ n, 1 ≤ D n) ∧
      ∀ n i s, s ∈ profileTimeInterval T → ∀ z : Phase,
        ‖iteratedFDeriv ℝ n (a i s) z‖ ≤ D n * japaneseBracket z ^ k n :=
    ⟨fun n => max (C n) 1, fun n => le_max_right _ _, fun n i s hs z =>
      (hCb n i s hs z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (pow_nonneg (mxu_br_nonneg z) _))⟩
  have hD0 : ∀ n, 0 ≤ D n := fun n => zero_le_one.trans (hD1 n)
  obtain ⟨K₀, hK₀, hcr⟩ := h3 hP (k 0)
  have hfixG : ∀ x : ℝ → Phase → Pos, MxuAdm T x → ∃ c : ℝ, 0 ≤ c ∧
      ∀ᶠ N in atTop, Good T f ε (S N) x c := by
    intro x hx
    obtain ⟨c, hc, hev⟩ := h4 hSI x hx.1 S hS ε hε
    exact ⟨c, hc, hev⟩
  obtain ⟨M, hMG, hMA, hMB⟩ : ∃ M : MxuAxioms (ℝ → Phase → Pos),
      (∀ N x c, M.Gd N x c ↔ (MxuAdm T x ∧ 0 ≤ c ∧ Good T f ε (S N) x c)) ∧
      (∀ x, M.Adm x ↔ MxuAdm T x) ∧ (∀ q x, M.Bd q x ↔ MxuBd T k D q x) :=
    ⟨{ Gd := fun N x c => MxuAdm T x ∧ 0 ≤ c ∧ Good T f ε (S N) x c
       Adm := fun x => MxuAdm T x
       Bd := fun q x => MxuBd T k D q x
       Ser := mxuSer
       K := fun N => (N : ℝ) * K₀ * D 0
       hK := fun N => mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hK₀) (hD0 0)
       hadd := fun _ x y c d hx hy => ⟨mxu_adm_add hx.1 hy.1, add_nonneg hx.2.1 hy.2.1,
         h1 hP hx.1 hy.1 hx.2.2 hy.2.2⟩
       hsmul := fun _ x c r hx => ⟨mxu_adm_smul r hx.1, mul_nonneg (abs_nonneg r) hx.2.1,
         h2 hP hx.1 hx.2.2⟩
       hmono := fun _ x c d hc hcd hx => ⟨hx.1, hc.trans hcd, mxu_good_mono hx.2.2 hcd⟩
       hcrude := fun N x q hq hx hb => by
         have hb' : MxuBd T k D q x := hb
         have hbd : ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
             ‖x s z‖ ≤ (q * D 0) * japaneseBracket z ^ k 0 := by
           intro s hs z
           have h0 := hb'.2 0 s hs z
           rw [norm_iteratedFDeriv_zero] at h0
           calc ‖x s z‖ ≤ q * (D 0 * japaneseBracket z ^ k 0) := h0
             _ = (q * D 0) * japaneseBracket z ^ k 0 := by ring
         have hG := hcr hε (S N) x hx (q * D 0) (mul_nonneg hq (hD0 0)) hbd
         have e : (N : ℝ) * K₀ * D 0 * q = (N : ℝ) * K₀ * (q * D 0) := by ring
         show MxuAdm T x ∧ 0 ≤ (N : ℝ) * K₀ * D 0 * q ∧
           Good T f ε (S N) x ((N : ℝ) * K₀ * D 0 * q)
         rw [e]
         exact ⟨hx, mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hK₀) (mul_nonneg hq (hD0 0)), hG⟩
       hfix := fun x hx => by
         obtain ⟨c, hc, hev⟩ := hfixG x hx
         exact ⟨c, hc, hev.mono fun N hN => ⟨hx, hc, hN⟩⟩
       hAdm0 := mxu_adm_zero T
       hBd0 := fun _ hq => mxu_bd_zero T k D hD0 hq
       hser_adm := fun q w b hb hw hs _ => by
         have hq : 0 ≤ q := mxu_bd_q_nonneg hT (hD1 0) (hb 0).2
         have hbb : ∀ i, MxuAdm T (b i) ∧ MxuBd T k D q (b i) := fun i => ⟨(hb i).1, (hb i).2⟩
         exact (h5 (T := T) k D hD0 q w b hq hbb hw hs).1
       hser_bd := fun q w b hq hb hw hs => by
         have hbb : ∀ i, MxuAdm T (b i) ∧ MxuBd T k D q (b i) := fun i => ⟨(hb i).1, (hb i).2⟩
         exact (h5 (T := T) k D hD0 q w b hq hbb hw hs).2
       hser_split := fun q w b n hb hw hs => by
         have hq : 0 ≤ q := mxu_bd_q_nonneg hT (hD1 0) (hb 0).2
         have hbb : ∀ i, MxuAdm T (b i) ∧ MxuBd T k D q (b i) := fun i => ⟨(hb i).1, (hb i).2⟩
         exact mxu_ser_split w b n (fun s z => mxu_ser_summable hq (hD0 0) hw hs hbb s z)
       hser_fin := fun _ w b n _ _ _ hz => mxu_ser_fin w b n hz }, fun _ _ _ => Iff.rfl,
         fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  have hfam : ∀ n, M.Adm (mxuTrunc T (a n)) ∧ M.Bd 1 (mxuTrunc T (a n)) := fun n =>
    ⟨(hMA _).2 (mxu_adm_trunc (ha.each n)),
      (hMB _ _).2 (mxu_bd_trunc fun m s hs z => hD m n s hs z)⟩
  have hgood' : ∀ c0 : ℝ, 0 ≤ c0 → ∃ᶠ N in atTop, ¬ M.Gd N (mxuTrunc T (a N)) c0 := by
    intro c0 hc0
    refine (hgood c0 hc0).mono fun N hN hG => hN ?_
    obtain ⟨-, -, hG3⟩ := (hMG N _ c0).1 hG
    have hmem : ∀ s ∈ Icc (0 : ℝ) T, s ∈ profileTimeInterval T := by
      intro s hs
      unfold profileTimeInterval
      exact ⟨hs.1, by linarith [hs.2]⟩
    exact mxu_good_congr (fun s hs => mxu_trunc_of_mem (a N) (hmem s hs)) hG3
  exact mxu_hump M (fun n => mxuTrunc T (a n)) 1 zero_le_one hfam hgood'

end RieszChaos.ProofsB.Mxw
