module

public import ChaosF.Section7.Proofs.SignedIncrRawProbe

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6
open scoped RealInnerProductSpace

/-- Keeping the charge inside the joint time integrand makes the
absolute and signed moment assemblies use the same exact kernel. -/
theorem signed_incr_work_density {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (Zh Z : Config N) (i j : Fin N) :
    let J := Icc L.I.b L.T'
    let D := fineK F.E F.Kt N
    let Y := ypos F L false Z i j
    let Q := Qhat F L χ Zh Z i j
    let V := F.coef L.I.a Z i j
    let u := F.mult L.I.a Z i j * F.mark L.I.a Z L.Em i j
    IntegrableOn (fun t => inner ℝ (D (Y t+Q t)) (V t)) J volume →
    IntegrableOn (fun t => inner ℝ (D (Y t)) (V t)) J volume →
    incr F L χ Zh Z i j =
      ∫ t in J, (charge N*u)*inner ℝ (D (Y t+Q t)-D (Y t)) (V t) := by
  dsimp only
  intro hq hy
  unfold incr Pred.workAt
  rw [integral_const_mul]
  simp only [inner_sub_left]
  rw [integral_sub hq hy]
  ring

/-- For a fixed right offset, the gate-weighted spatial integrand
uses the uncapped left probe. There is no assertion about points where
the gate is zero, and no loss from the other frozen offsets. -/
theorem signed_incr_work_raw_left {F : Pred} {N n : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (Zh : Config N) (M : Fin n → Fin N × Fin N) (hM : IsMatching M) (ξ : Fin N → Pos)
    (C : Finset (Fin n)) (ω : Fin n → Pos × Pos) (e : Fin n)
    (x y : Pos) (hx : ‖x‖ ≤ 1) (hne : (M e).1 ≠ (M e).2)
    (t : ℝ) :
    let s := L.I.a
    let Z (u v : Pos) := shift Zh (freeze M C e (glue M ξ (Function.update ω e (u,v))))
    let i := (M e).1
    let j := (M e).2
    let Z₀ := frozenRawArray Zh M ξ C ω e x
    let Y := (F.path s Z₀ i t+F.corr s Z₀ i j t).1-(F.pred s (Z 0 y) j i t).1
    let V := F.coef s (Z x y) i j t
    let D := fineK F.E F.Kt N
    let Q := Qhat F L χ Zh (Z x y) i j t
    let g := F.mult s (Z x y) i j
    let u := g*F.mark s (Z x y) L.Em i j
    (g≠0 → F.den s (Z x y) i j=1) →
    u*inner ℝ (D (ypos F L false (Z x y) i j t+Q)-D (ypos F L false (Z x y) i j t)) V =
      u*inner ℝ (D (Y+Q)-D Y) V := by
  dsimp only
  intro hd
  by_cases hg : F.mult L.I.a (shift Zh (freeze M C e (glue M ξ (Function.update ω e (x,y)))))
      (M e).1 (M e).2 = 0
  · simp only [hg,zero_mul]
  · have he := signed_incr_relative_raw_left L.I.a t Zh M hM ξ C ω e x y hx hne (hd hg)
    change ypos F L false (shift Zh (freeze M C e (glue M ξ (Function.update ω e (x,y)))))
      (M e).1 (M e).2 t = _ at he
    rw [he]

end ChaosF.S7
