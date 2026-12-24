module
public import ChaosF.Section4.Proofs.PriceColourAssembly

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000 in
theorem price_finish_at {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (ht' : I.InTime E.T) (hN3 : 3≤N)
    (hh : 0<I.h) (hh1 : I.h≤1) (hd : 0<I.d) (hdN : (N:ℝ)⁻¹≤I.d)
    (hlarge : 32+2*Cf≤(N:ℝ)) (he : 0<E.ε N)
    (hsm₁ : Cf*I.h≤1/16) (hsm₂ : Cf*I.h^2≤1/16)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (back : Bool) (Z : Config N)
    (D : Finset (Fin N)) (Bad : Finset (Fin N → Bool)) (H : ℝ) (hH : 0≤H)
    (hΩb : Omega (E.ε N) I.h N≤2*(N:ℝ)^2)
    (hUcap : ∀ z z',0≤priceImpulseCap I E back z z' ∧ priceImpulseCap I E back z z'≤Omega (E.ε N) I.h N)
    (hBad : (Bad.card:ℝ)≤(2*Real.exp (-likelihoodScale N))*(2:ℝ)^N)
    (hgood : ∀ c∉Bad,priceColourCross (fun i j=>priceImpulseCap I E back (Z i) (Z j)) Dᶜ
      (fun c i => priceExtS I E χ I.d back (priceFirst c) Z i+charge N*I.h) c≤H) :
    ∃ s : Fin N → Fin N → ℝ,
      (∀ i j,∀ t∈Icc I.a I.b,‖I.extImp E χ I.d back Z ((univ.erase i).erase j) t i‖ ≤ s i j) ∧
      ∑ i∈Dᶜ,∑ j∈(Dᶜ.erase i).filter (fun j => I.near E back (Z i) (Z j) ∧
        I.pb E back (Z i) (Z j)^2/I.pu E back (Z i) (Z j)≤I.h/likelihoodScale N ∧
        I.h*I.pb E back (Z i) (Z j)/I.pr E back (Z i) (Z j)≤Omega (E.ε N) I.h N),
        I.h*I.pb E back (Z i) (Z j)/I.pr E back (Z i) (Z j)*(s i j+charge N*I.h)≤
          8*(H+(2*Real.exp (-likelihoodScale N))*(6*(N:ℝ)^9)) := by
  classical
  have hN2 : 2≤N := by omega
  let p := likelihoodScale N
  let Ω := Omega (E.ε N) I.h N
  let U := priceImpulseCap I E back
  let B := fun (c : Fin N → Bool) (Z : Config N) i => priceExtS I E χ I.d back (priceFirst c) Z i
  let A := fun c Z i => B c Z i+charge N*I.h
  have hB0 (c : Fin N → Bool) (Z : Config N) (i : Fin N) : 0≤B c Z i := price_ext_s_nonneg I E χ I.d back _ Z i
  have hq : 0≤charge N := by unfold charge; positivity
  have hA0 (c : Fin N → Bool) (Z : Config N) (i : Fin N) : 0≤A c Z i := add_nonneg (hB0 c Z i) (mul_nonneg hq hh.le)
  have hAp (c : Fin N → Bool) (i : Fin N) : A c Z i≤3*(N:ℝ)^5 := by
    have h1 := (price_ext_uniform I E hE ht' hN2 hh hlarge χ hχ I.d hd hdN he back (priceFirst c) Z).2 i
    have hq1 : charge N≤1 := by unfold charge; exact inv_le_one_of_one_le₀ (by exact_mod_cast (show 1≤N by omega))
    have hB1 : B c Z i≤2*(N:ℝ)^5 := h1.trans (mul_le_of_le_one_right (by positivity) hh1)
    have hq2 := mul_le_of_le_one_right hq hh1
    have hN5 : 1≤(N:ℝ)^5 := one_le_pow₀ (by exact_mod_cast (show 1≤N by omega))
    unfold A
    linarith
  have hall (c : Fin N → Bool) : priceColourCross (fun i j=>U (Z i) (Z j)) Dᶜ (fun c i=>A c Z i) c≤6*(N:ℝ)^9 :=
    price_cross_polynomial _ _ _ (fun i j=>⟨(hUcap _ _).1,(hUcap _ _).2.trans hΩb⟩) (fun c i=>⟨hA0 c Z i,hAp c i⟩) c
  let s := fun (i j : Fin N) => if i=j then 2*(N:ℝ)^5*I.h else priceColourS (fun c i=>B c Z i) i j
  refine ⟨s,?_,?_⟩
  · intro i j t ht₁
    change _ ≤ (if i=j then 2*(N:ℝ)^5*I.h else priceColourS (fun c i=>B c Z i) i j)
    by_cases hij : i=j
    · rw [if_pos hij]
      obtain ⟨h1,h2⟩ := price_ext_uniform I E hE ht' hN2 hh hlarge χ hχ I.d hd hdN he back ((univ.erase i).erase j) Z
      exact (h1 i t ht₁).trans (h2 i)
    · rw [if_neg hij]
      exact price_ext_colour_bound I E hE ht' hN3 hh hlarge χ hχ I.d hd hdN he back Z i j hij t ht₁
  · let P := fun (i j : Fin N) => I.near E back (Z i) (Z j) ∧ I.pb E back (Z i) (Z j)^2/I.pu E back (Z i) (Z j)≤I.h/p ∧
        I.h*I.pb E back (Z i) (Z j)/I.pr E back (Z i) (Z j)≤Ω
    let W := fun (i j : Fin N) => I.h*I.pb E back (Z i) (Z j)/I.pr E back (Z i) (Z j)
    have hW (i : Fin N) (_ : i∈Dᶜ) (j : Fin N) (hj : j∈(Dᶜ.erase i).filter (P i)) : W i j≤U (Z i) (Z j) := by
      apply le_min (mem_filter.mp hj).2.2.2
      exact price_impulse_majorant I E hE ht' hN2 hh hh1 hsm₁ hsm₂ back (Z i) (Z j)
    calc
      _ = ∑ i∈Dᶜ,∑ j∈(Dᶜ.erase i).filter (P i),W i j*(priceColourS (fun c i=>B c Z i) i j+charge N*I.h) := by
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j hj
        simp only [s,(ne_of_mem_erase (mem_filter.mp hj).1).symm,if_false]
        rfl
      _ ≤ 8*(H+(2*Real.exp (-p))*(6*(N:ℝ)^9)) := by
        have hx := price_colour_selection hN2 Dᶜ (fun i j => U (Z i) (Z j)) W (fun i j=>(hUcap _ _).1) (fun c i=>B c Z i) (fun c i=>hB0 c Z i)
          (charge N*I.h) (mul_nonneg hq hh.le) P (fun i hi j hj => hW i hi j (by simpa only [mem_filter] using hj)) Bad H _ _ hH (by positivity) hgood hall hBad
        convert hx using 1
        apply sum_congr rfl
        intro i hi
        apply sum_congr
        · ext j; simp only [mem_filter]
        · intros; rfl

end ChaosF.Proofs
