module

public import RieszChaos.ProofsB.MaxwellLayer.MxuA
public import RieszChaos.ProofsB.MaxwellLayer.MxwDefs

/-! # The gliding hump for symbols: definitions of the concrete instance -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

/-- A symbol set to zero outside the time interval. -/
noncomputable def mxuTrunc (T : ℝ) (a : ℝ → Phase → Pos) : ℝ → Phase → Pos := by
  classical exact fun s z => if s ∈ profileTimeInterval T then a s z else 0

/-- Polynomial bounds, and zero outside the time interval. -/
def MxuAdm (T : ℝ) (a : ℝ → Phase → Pos) : Prop :=
  UniformPolynomialSymbolBounds T a ∧ ∀ s, s ∉ profileTimeInterval T → a s = 0

/-- Bounds of all orders by `q` times fixed polynomial weights. -/
def MxuBd (T : ℝ) (k : ℕ → ℕ) (C : ℕ → ℝ) (q : ℝ) (a : ℝ → Phase → Pos) : Prop :=
  (∀ s, s ∉ profileTimeInterval T → a s = 0) ∧
    ∀ n, ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
      ‖iteratedFDeriv ℝ n (a s) z‖ ≤ q * (C n * japaneseBracket z ^ k n)

/-- The weighted series of a sequence of symbols. -/
noncomputable def mxuSer (w : ℕ → ℝ) (b : ℕ → ℝ → Phase → Pos) : ℝ → Phase → Pos :=
  fun s z => ∑' i, w i • b i s z

/-- Integrability of the kernel of a symbol of polynomial growth, uniformly in time. -/
def MxuKerBound : Prop := ∀ {T : ℝ} {f : ℝ → Phase → ℝ}, PolyProfile T f → ∀ k : ℕ,
  ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ s ∈ profileTimeInterval T, ∀ x : Phase → Pos, Measurable x →
    ∀ M : ℝ, 0 ≤ M → (∀ z, ‖x z‖ ≤ M * japaneseBracket z ^ k) →
      (∀ z, Integrable (ker x (rieszKernel 2) z) (vlasovMeasure f s)) ∧
      Integrable (Function.uncurry (ker x (rieszKernel 2)))
        ((vlasovMeasure f s).prod (vlasovMeasure f s)) ∧
      ∫ p : Phase × Phase, |ker x (rieszKernel 2) p.1 p.2|
        ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) ≤ K₀ * M

/-- Additivity of `Good`. -/
def MxuGoodAdd : Prop := ∀ {T : ℝ} {f : ℝ → Phase → ℝ}, PolyProfile T f → ∀ {ε : ℝ} {N : ℕ}
  {S : ℝ → Config N → Config N} {a b : ℝ → Phase → Pos} {C D : ℝ}, MxuAdm T a → MxuAdm T b →
    Good T f ε S a C → Good T f ε S b D → Good T f ε S (a + b) (C + D)

/-- Homogeneity of `Good`. -/
def MxuGoodSmul : Prop := ∀ {T : ℝ} {f : ℝ → Phase → ℝ}, PolyProfile T f → ∀ {ε : ℝ} {N : ℕ}
  {S : ℝ → Config N → Config N} {a : ℝ → Phase → Pos} {C r : ℝ}, MxuAdm T a →
    Good T f ε S a C → Good T f ε S (r • a) (|r| * C)

/-- The crude bound, with the correction zero. -/
def MxuGoodCrude : Prop := ∀ {T : ℝ} {f : ℝ → Phase → ℝ}, PolyProfile T f → ∀ k : ℕ,
  ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ {ε : ℝ}, 0 < ε → ∀ {N : ℕ} (S : ℝ → Config N → Config N)
    (a : ℝ → Phase → Pos), MxuAdm T a → ∀ q : ℝ, 0 ≤ q →
      (∀ s ∈ profileTimeInterval T, ∀ z, ‖a s z‖ ≤ q * japaneseBracket z ^ k) →
        Good T f ε S a ((N : ℝ) * K₀ * q)

/-- A fixed symbol is good for all large particle numbers. -/
def MxuGoodFixed : Prop := ∀ {T : ℝ} {f : ℝ → Phase → ℝ}, SymbolInput T f →
  ∀ a : ℝ → Phase → Pos, UniformPolynomialSymbolBounds T a →
    ∀ S : (N : ℕ) → ℝ → Config N → Config N, (∀ N, IsRieszParticleFlow 2 (S N)) →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, Good T f ε (S N) a C

/-- The weighted series of a bounded family is a symbol. -/
def MxuSeriesAdm : Prop := ∀ {T : ℝ} (k : ℕ → ℕ) (C : ℕ → ℝ), (∀ n, 0 ≤ C n) → ∀ (q : ℝ)
  (w : ℕ → ℝ) (b : ℕ → ℝ → Phase → Pos), 0 ≤ q → (∀ i, MxuAdm T (b i) ∧ MxuBd T k C q (b i)) →
    (∀ i, 0 ≤ w i) → Summable w →
      MxuAdm T (mxuSer w b) ∧ MxuBd T k C (q * ∑' i, w i) (mxuSer w b)

end RieszChaos.ProofsB.Mxw
