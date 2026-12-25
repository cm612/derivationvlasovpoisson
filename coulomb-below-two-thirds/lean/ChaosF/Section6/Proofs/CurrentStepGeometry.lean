module
public import ChaosF.Section6.Proofs.CurrentRestartGrid

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical Filter ChaosF.S6 ChaosF.S7

/-- The fine graph visit radius fits inside the contact-list threshold
d/2. This is distinct from the larger annulus threshold dPlus, which
needs its own receiver omission test. -/
theorem current_small_radius :
    ∃ N₀ : ℕ,∀ N≥N₀,2≤N→20*scRf N≤scd N/2 := by
  have ht := (tendsto_rpow_neg_atTop (show 0<(131360:ℝ)*eta by norm_num [eta])).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨n,hn⟩ := eventually_atTop.mp (ht.eventually (eventually_le_nhds (show 0<(1/40:ℝ) by norm_num)))
  refine ⟨n,?_⟩
  intro N hN h2
  have hp : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have he : scRf N=scd N*(N:ℝ)^(-(131360*eta)) := by
    unfold scRf scd powScale
    rw [←Real.rpow_add hp]
    congr 1
    norm_num [eta]
  rw [he]
  have h := mul_le_mul_of_nonneg_left (hn N hN) (show 0≤20*scd N by unfold scd powScale; positivity)
  nlinarith only [h]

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
      exact hprice

theorem current_prices_mono {N : ℕ} (I : Step N) (E : Env) (back : Bool)
    (S : Finset (Fin N)) (Z : Config N) (Λ Λ' : ℝ) (hΛ : Λ≤Λ') (hh : 0≤I.h)
    (h : I.Prices E back Λ S Z) : I.Prices E back Λ' S Z :=
  ⟨h.speed,fun i hi=>(h.degree i hi).trans hΛ,
    h.sum₁.trans (mul_le_mul_of_nonneg_right hΛ hh),
    h.sum₂.trans (mul_le_mul_of_nonneg_right hΛ (mul_nonneg hh (Real.sqrt_nonneg _))),
    h.max₁,h.max₂,h.max₃⟩

end ChaosF.Proofs
