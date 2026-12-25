module
public import ChaosF.Section6.Proofs.CurrentRadius
public import ChaosF.Section6.Proofs.CurrentRestartGrid

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical Filter ChaosF.S6 ChaosF.S7

theorem current_prices_geometry {N : ℕ} (I I' : Step N) (E : Env)
    (ha : I.a=I'.a) (hb : I.b=I'.b) (hh : I.h=I'.h) (hd : I.d=I'.d)
    (back : Bool) (Λ : ℝ) (S : Finset (Fin N)) (Z : Config N)
    (hprice : I.Prices E back Λ S Z) : I'.Prices E back Λ S Z := by
  cases I with
  | mk a b h d J P =>
    cases I' with
    | mk a' b' h' d' J' P' =>
      dsimp only at ha hb hh hd
      subst a';subst b';subst h';subst d'
      exact ⟨hprice.speed,hprice.degree,hprice.sum₁,hprice.sum₂,hprice.max₁,hprice.max₂,hprice.max₃⟩

theorem current_prices_mono {N : ℕ} (I : Step N) (E : Env) (back : Bool)
    (S : Finset (Fin N)) (Z : Config N) (Λ Λ' : ℝ) (hΛ : Λ≤Λ') (hh : 0≤I.h)
    (h : I.Prices E back Λ S Z) : I.Prices E back Λ' S Z :=
  ⟨h.speed,fun i hi=>(h.degree i hi).trans hΛ,
    h.sum₁.trans (mul_le_mul_of_nonneg_right hΛ hh),
    h.sum₂.trans (mul_le_mul_of_nonneg_right hΛ (mul_nonneg hh (Real.sqrt_nonneg _))),
    h.max₁,h.max₂,h.max₃⟩

end ChaosF.Proofs
