module

public import ChaosF.Section4.StepNodes

/-! # Part F, Section 5: the averaged force at the intermediate range (L4190-5331), definitions

`K^mid = χ(|·|/R) \widetilde K_ρ` is cut into dyadic shells of radius `r ∈ [N^{-5}, 2R]`, and the averaging interval `[0,τ]` into the lags `[0,h]` and dyadic intervals.  A `Piece` is a shell
together with an interval of lags; it gives a part `P` of the primitive `P_b`, and a visit weight `I`.  The end configurations of a step are `w = y` (`back = false`) and `w = z` (`back = true`);
both have the product law at the time `b` in the tests.
-/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical
open scoped ENNReal

namespace S5

/-- `[e] = (h e_x, e_v)`. -/
def bracket (h : ℝ) (s : Phase) : Phase := (h • s.1, s.2)

/-! ## Pieces -/

/-- A radial force on the scale `r`, with the size of `\widetilde K_ρ`. -/
structure IsShell (B : ℕ → ℝ) (r ρ : ℝ) (Kr : Pos → Pos) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) Kr
  radial : ∃ g : ℝ → ℝ, ∀ x, Kr x = g ‖x‖ • x
  support : ∀ x, 2 * r < ‖x‖ → Kr x = 0
  bounds : ∀ (j : ℕ) x, ‖iteratedFDeriv ℝ j Kr x‖ ≤ B j * (r ^ j * max r ρ ^ 2)⁻¹

/-- The shell `(χ(|x|/r) - χ(2|x|/r)) K`. -/
noncomputable def shellK (χ : ℝ → ℝ) (K : Pos → Pos) (r : ℝ) (x : Pos) : Pos := (χ (‖x‖ / r) - χ (2 * ‖x‖ / r)) • K x

/-- The admissible intervals of lags `[v₀, v]`. -/
def IsLag (h τ v₀ v : ℝ) : Prop := (v₀ = 0 ∧ v = h) ∨ (h ≤ v₀ ∧ v₀ < v ∧ v ≤ 2 * v₀ ∧ v ≤ τ)

structure Piece where
  K : Pos → Pos
  r : ℝ
  v₀ : ℝ
  v : ℝ

namespace Piece
variable (Q : Piece) (E : Env) (N : ℕ)

structure Ok (B : ℕ → ℝ) : Prop where
  shell : IsShell B Q.r (scRho N) Q.K
  low : (N : ℝ) ^ (-5 : ℝ) ≤ Q.r
  high : Q.r ≤ 2 * scTau N
  lag : IsLag (scH N) (scTau N) Q.v₀ Q.v

/-- `a_r = max(r,ρ)`, `U_r = q r/a_r²`, `ℓ = min(1, r/v)`, `m = N τ r²`. -/
noncomputable def ar : ℝ := max Q.r (scRho N)
noncomputable def U : ℝ := charge N * Q.r / Q.ar N ^ 2
noncomputable def ell : ℝ := min 1 (Q.r / Q.v)
noncomputable def m : ℝ := N * scTau N * Q.r ^ 2

/-- The part of the primitive `P_t`. -/
noncomputable def P (t : ℝ) (z z' : Phase) : ℝ :=
  charge N * ∫ u in Q.v₀..Q.v, (1 - u / scTau N) * centredScore E.f Q.K (t + u) (E.φ (t + u) t z) (E.φ (t + u) t z')

/-- The weight `I`, with the ball of radius `A r`. -/
noncomputable def I (A t : ℝ) (z z' : Phase) : ℝ :=
  Q.m N / N + Q.r⁻¹ * ∫ u in Q.v₀..Q.v, if ‖(E.φ (t + u) t z).1 - (E.φ (t + u) t z').1‖ ≤ A * Q.r then
    Q.ell + min 1 (Q.r + ‖(E.φ (t + u) t z).2 - (E.φ (t + u) t z').2‖) else 0

/-- `(s, s') ↦ P(z + [s], z' + [s'])`. -/
noncomputable def F (t : ℝ) (z z' : Phase) (s : Phase × Phase) : ℝ := Q.P E N t (z + bracket (scH N) s.1) (z' + bracket (scH N) s.2)

/-- `G_{ij}`: the scaled derivative in the first mark, as a linear form. -/
noncomputable def G (t : ℝ) (z z' : Phase) : Phase →L[ℝ] ℝ := (fderiv ℝ (Q.F E N t z z') 0).comp (ContinuousLinearMap.inl ℝ Phase Phase)

/-- `Q_r = τ³ r/(p a_r²)`; the shell is central if `Q_r ≥ N^{-ξ/2}`, `ξ = η/100`. -/
noncomputable def Qr : ℝ := scTau N ^ 3 * Q.r / (likelihoodScale N * Q.ar N ^ 2)
def Central : Prop := (N : ℝ) ^ (-(eta / 200)) ≤ Q.Qr N
noncomputable def kap : ℝ := (N : ℝ) ^ (-(eta / 100)) / Q.Qr N
noncomputable def tc : ℝ := Q.kap N * Q.ell

end Piece

/-! ## Scales -/

/-- `t_* = N^{-ξ} p ρ²/τ⁴`, `a_th = t_*/h`, `E_* = h(D p^{1/3} + q/d²)`, `G_* = 1 + N h³`, `r_c = N^{ξ/2} τ³/p`, `B_*' = √(pq/h) + pq/h²`, `R₁ = N^{-1/5}`. -/
noncomputable def tStar (N : ℕ) : ℝ := (N : ℝ) ^ (-(eta / 100)) * likelihoodScale N * scRho N ^ 2 / scTau N ^ 4
noncomputable def aTh (N : ℕ) : ℝ := tStar N / scH N
noncomputable def eStar (N : ℕ) : ℝ := scH N * a0 (scd N) N
noncomputable def gStar (N : ℕ) : ℝ := 1 + N * scH N ^ 3
noncomputable def rc (N : ℕ) : ℝ := (N : ℝ) ^ (eta / 200) * scTau N ^ 3 / likelihoodScale N
noncomputable def bStar' (N : ℕ) : ℝ := Real.sqrt (likelihoodScale N * charge N / scH N) + likelihoodScale N * charge N / scH N ^ 2
noncomputable def R1 (N : ℕ) : ℝ := (N : ℝ) ^ (-(1 / 5 : ℝ))

/-! ## The impulses at the end of the step -/

/-- The array at the end `b` of the step: `y` for `back = false`, `z` for `back = true`. -/
def fin {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N) (back : Bool) : Config N := I.ref E Z back I.b

/-- The impulse `A_{ik}` on the step as a function of the marks at the end `b`. -/
noncomputable def endImp {N : ℕ} (I : Step N) (E : Env) (back : Bool) (z z' : Phase) : Phase :=
  impulseVec I.h (I.from' back) (I.to' back) fun u => charge N • E.K N ((E.φ u I.b z).1 - (E.φ u I.b z').1) - ((N : ℝ) - 1)⁻¹ • ChaosF.E E.f u (E.φ u I.b z).1

/-- The bounded linear maps depending on the receiving mark. -/
structure IsRecv (CM : ℝ) (M : Phase → Phase → Phase) : Prop where
  meas : Measurable (Function.uncurry M)
  linear : ∀ z, IsLinearMap ℝ (M z)
  bound : ∀ z s, ‖M z s‖ ≤ CM * ‖s‖

/-- `-S_h^{-1} DΦ_{a,b}(Φ_{b,a}(z)) S_h`, which turns a backward impulse into a forward one. -/
noncomputable def recvBack {N : ℕ} (I : Step N) (E : Env) (z s : Phase) : Phase :=
  -bracket I.h⁻¹ (fderiv ℝ (E.φ I.b I.a) (E.φ I.a I.b z) (bracket I.h s))

/-- The coefficients `a_{ik}`, `a_{ii} = 0`. -/
noncomputable def coefA {N : ℕ} (I : Step N) (E : Env) (back : Bool) (M : Phase → Phase → Phase) (w : Config N) (i k : Fin N) : Phase :=
  if k = i then 0 else M (w i) (endImp I E back (w i) (w k))

/-- The admissible truncations `C = g(a)`; the last coordinate records a discarded impulse. -/
structure IsClip (ell ts : ℝ) (g : Phase → Phase × ℝ) : Prop where
  meas : Measurable g
  small : ∀ u, ‖u‖ ≤ ts → g u = (u, 0)
  linear : ∀ u, ‖g u‖ ≤ ‖u‖
  bound : ∀ u, ‖g u‖ ≤ 2 * (ell + ts)

/-- The truncation on non-central shells. -/
noncomputable def clipN (ell ts : ℝ) (u : Phase) : Phase × ℝ := if ‖u‖ ≤ max ell ts then (u, 0) else (0, ell)
/-- The smooth cutoff `χ_c` on phase space. -/
noncomputable def chiC (χ : ℝ → ℝ) (u : Phase) : ℝ := χ ‖u.1‖ * χ ‖u.2‖
/-- `ϑ(u) = 1 - χ_c(u/ℓ)²`, `φ(u) = u χ_c(u/ℓ)²`, `ψ(u) = u 1(|u| ≤ t_c)`. -/
noncomputable def theta (χ : ℝ → ℝ) (ell : ℝ) (u : Phase) : ℝ := 1 - chiC χ (ell⁻¹ • u) ^ 2
noncomputable def clipPhi (χ : ℝ → ℝ) (ell : ℝ) (u : Phase) : Phase × ℝ := (chiC χ (ell⁻¹ • u) ^ 2 • u, 0)
noncomputable def clipPsi (tc : ℝ) (u : Phase) : Phase × ℝ := if ‖u‖ ≤ tc then (u, 0) else 0

/-- `c_i(g) = ∑_{k ≠ i} g(a_{ik})`, over all sources. -/
noncomputable def coefC {N : ℕ} {α : Type*} [AddCommMonoid α] (g : Phase → α) (a : Fin N → Fin N → Phase) (i : Fin N) : α := ∑ k ∈ Finset.univ.erase i, g (a i k)

/-- `F₀(u) = u min(u,1)`, `F₁(u) = min(u, u³)`. -/
noncomputable def F0 (u : ℝ) : ℝ := u * min u 1
noncomputable def F1 (u : ℝ) : ℝ := min u (u ^ 3)

/-! ## The edges on the central shells -/

section Edges
variable {N : ℕ} (a : Fin N → Fin N → Phase) (ell tc : ℝ)

/-- The edges `ik`: `|a_{ik}| > t_c`. -/
noncomputable def edges (i : Fin N) : Finset (Fin N) := (Finset.univ.erase i).filter fun k => tc < ‖a i k‖
/-- `d_{ik} = min(1, |a_{ik}|²/ℓ²)`, `z_{ik} = √d_{ik}`. -/
noncomputable def edgeD (i k : Fin N) : ℝ := min 1 (‖a i k‖ ^ 2 / ell ^ 2)
noncomputable def rowD (i : Fin N) : ℝ := ∑ k ∈ edges a tc i, edgeD a ell i k
noncomputable def rowZ (i : Fin N) : ℝ := ∑ k ∈ edges a tc i, Real.sqrt (edgeD a ell i k)
noncomputable def rowB (i : Fin N) : ℝ := ∑ k ∈ edges a tc i, edgeD a ell i k * (rowZ a ell tc i - Real.sqrt (edgeD a ell i k))
/-- `u_i = |c_i(ψ)|/ℓ`. -/
noncomputable def rowU (i : Fin N) : ℝ := ‖coefC (clipPsi tc) a i‖ / ell

end Edges

/-- The defect of the trapezoidal rule `𝒟_{ij}(w; a, b')`, for the function `F = P(w_i + [·], w_j + [·])`. -/
noncomputable def trap (χ : ℝ → ℝ) (ell : ℝ) (F : Phase × Phase → ℝ) (a b' : Phase) : ℝ :=
  (1 - theta χ ell a) * (1 - theta χ ell b') * (F (a, b') - F 0 - (fderiv ℝ F 0 (a, b') + fderiv ℝ F (a, b') (a, b')) / 2)

/-- The polynomial grid of centres of balls. -/
def posGrid (N : ℕ) : Set Pos := {x | ‖x‖ ≤ (N : ℝ) ^ 4 ∧ ∀ i, ∃ k : ℤ, x i = k * (N : ℝ) ^ (-10 : ℝ)}
/-- `x_i` lies in one of the balls of radius `y` with centres in `Cs`. -/
def InBalls (y : ℝ) (Cs : Finset Pos) (x : Pos) : Prop := ∃ c ∈ Cs, ‖x - c‖ ≤ y

/-! ## The outputs of the tests at one end of the step -/

/-- The estimates on a non-central shell at one end, with the total error `δ`: the first variation (used at `y` only) and the positive remainder. -/
structure NoncentralTests {N : ℕ} (Q : Piece) (E : Env) (A t : ℝ) (w : Config N) (a : Fin N → Fin N → Phase) (S : Finset (Fin N)) (δ : ℝ) : Prop where
  linear : |∑ i ∈ S, ∑ j ∈ S.erase i, Q.G E N t (w i) (w j) (coefC (clipN Q.ell (tStar N)) a i).1| ≤ δ
  positive : ∑ i ∈ S, ∑ j ∈ S.erase i, Q.U N * Q.I E N A t (w i) (w j) * F0 (‖coefC (clipN Q.ell (tStar N)) a i‖ / Q.ell) ≤ δ

/-- The estimates on a central shell at one end, with the total error `δ` and the exceptional set `𝒜` (`central:linear`, `central:theta`, `central:defect`, `central:rare`, `central:cubes`, and the
absolute sum over the pairs meeting `𝒜`). -/
structure CentralTests {N : ℕ} (χ : ℝ → ℝ) (Q : Piece) (E : Env) (A t : ℝ) (w : Config N) (a : Fin N → Fin N → Phase) (𝒜 S : Finset (Fin N)) (Λ δ : ℝ) : Prop where
  degree : ∀ i ∈ S, ((edges a (Q.tc N) i).card : ℝ) ≤ Λ
  linear : |∑ i ∈ S, ∑ j ∈ S.erase i, Q.G E N t (w i) (w j) (coefC (clipPhi χ Q.ell) a i).1| ≤ δ
  theta : |∑ i ∈ S, ∑ j ∈ S.erase i, Q.P E N t (w i) (w j) * coefC (theta χ Q.ell) a i| ≤ δ
  defect : |∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ edges a (Q.tc N) i, trap χ Q.ell (Q.F E N t (w i) (w j)) (a i k) 0| ≤ δ
  rare : ∑ i ∈ S, ∑ j ∈ S.erase i, Q.U N * Q.I E N A t (w i) (w j) * (rowD a Q.ell (Q.tc N) i * (Q.kap N + rowZ a Q.ell (Q.tc N) j) + rowB a Q.ell (Q.tc N) i) ≤ δ
  cubes : ∑ i ∈ S \ 𝒜, ∑ j ∈ (S \ 𝒜).erase i, Q.U N * Q.I E N A t (w i) (w j) * (F1 (rowU a Q.ell (Q.tc N) i) +
    rowD a Q.ell (Q.tc N) i * (min 1 (rowU a Q.ell (Q.tc N) i) + min 1 (rowU a Q.ell (Q.tc N) j))) ≤ δ
  exceptional : ∑ i ∈ S, ∑ j ∈ S.erase i, (if i ∈ 𝒜 ∨ j ∈ 𝒜 then Q.U N * Q.I E N A t (w i) (w j) *
    (1 + rowZ a Q.ell (Q.tc N) i + rowZ a Q.ell (Q.tc N) j + (‖coefC (clipPhi χ Q.ell) a i‖ + ‖coefC (clipPhi χ Q.ell) a j‖) / Q.ell) else 0) ≤ δ

end S5

end ChaosF
