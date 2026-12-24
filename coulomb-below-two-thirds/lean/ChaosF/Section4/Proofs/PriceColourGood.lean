module
public import ChaosF.Section4.Proofs.PriceEventAssembly

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

/-- The square test bounds the total coefficient on the first colour, and
the common near-omission bound gives a uniform bound for each column. -/
theorem price_colour_good {N : ℕ} (I : Step N) (E : Env) (χ : ℝ → ℝ) (back : Bool)
    (Z : Config N) (D : Finset (Fin N)) (c : Fin N → Bool) (Ce Cp : ℝ) (me : ℕ)
    (hN : 2≤N) (hh : 0<I.h) (hh1 : I.h≤1) (hd : 0<I.d) (hd1 : I.d≤1)
    (hNh : 1≤(N:ℝ)*I.h) (hCe : 0<Ce) (hCp : 0<Cp) (hΩ : 1≤Omega (E.ε N) I.h N)
    (hcap : ∀ z z',0≤priceImpulseCap I E back z z' ∧ priceImpulseCap I E back z z'≤Omega (E.ε N) I.h N)
    (hsym : ∀ z z',priceImpulseCap I E back z z'=priceImpulseCap I E back z' z)
    (hrows : ∀ j∉D,∑ i∈Dᶜ,priceImpulseCap I E back (Z j) (Z i)≤Cp*logScale N^2*Omega (E.ε N) I.h N)
    (h₂ : ∑ i,priceExtS I E χ I.d back (priceFirst c) Z i^2≤Ce*logScale N^me*I.h)
    (hfar : ∀ i,priceExtS I E χ (iv_r N) back (priceFirst c) Z i≤Ce*logScale N^me*I.h*a0 I.d N)
    (hnear : ∀ i∉D, priceExtS I E χ I.d back (priceFirst c) Z i≤
      priceExtS I E χ (iv_r N) back (priceFirst c) Z i+Ce*logScale N^me*I.h*a0 I.d N) :
    let A := fun (c : Fin N → Bool) (Z : Config N) i => priceExtS I E χ I.d back (priceFirst c) Z i+charge N*I.h
    (∑ i∈Dᶜ.filter (fun i => c i=true),A c Z i)≤(Ce+2)*logScale N^me*Real.sqrt ((N:ℝ)*I.h) ∧
    ∀ j∈Dᶜ.filter (fun j => c j=false),priceColumn (priceImpulseCap I E back) A c D Z j≤
      (2*Ce+1)*Cp*logScale N^(me+2)*Omega (E.ε N) I.h N*I.h*(a0 I.d N+I.h) := by
  classical
  let A := fun (c : Fin N → Bool) (Z : Config N) i => priceExtS I E χ I.d back (priceFirst c) Z i+charge N*I.h
  have hL : 1≤logScale N := eib_L_ge_one hN
  have hL' : 1≤logScale N^me := one_le_pow₀ hL
  have hq : 0≤charge N := by unfold charge; positivity
  have hqA : charge N≤a0 I.d N := by
    unfold a0
    have h1 : charge N≤charge N/I.d^2 := by
      apply (le_div_iff₀ (by positivity)).2
      exact mul_le_of_le_one_right hq (pow_le_one₀ hd.le hd1)
    have h2 : 0 ≤ scD N*likelihoodScale N^(1/3:ℝ) := by unfold scD likelihoodScale; positivity
    linarith
  have hA0 (i : Fin N) : 0≤A c Z i := add_nonneg (price_ext_s_nonneg I E χ I.d back _ Z i) (mul_nonneg hq hh.le)
  refine ⟨?_,?_⟩
  · calc
      _ ≤ ∑ i,A c Z i := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hA0 i
      _ ≤ _ := price_sum_envelope hN I.h Ce hh hh1 hNh hCe.le me _ (price_ext_s_nonneg I E χ I.d back _ Z) h₂
  · intro j hj
    have hjD : j∉D := mem_compl.mp (mem_filter.mp hj).1
    let V₀ := (2*Ce+1)*logScale N^me*I.h*(a0 I.d N+I.h)
    have hV₀ : 0≤V₀ := by unfold V₀; have ha0 := hq.trans hqA; positivity
    have hAi (i : Fin N) (hi : i∈Dᶜ) : A c Z i≤V₀ := by
      have h1 : priceExtS I E χ I.d back (priceFirst c) Z i≤2*(Ce*logScale N^me*I.h*a0 I.d N) := by linarith [hnear i (mem_compl.mp hi),hfar i]
      have h2 : charge N*I.h≤logScale N^me*I.h*a0 I.d N := by
        have he : I.h≤logScale N^me*I.h := by nlinarith
        calc
          _ ≤ a0 I.d N*I.h := mul_le_mul_of_nonneg_right hqA hh.le
          _ ≤ _ := by rw [mul_comm (a0 I.d N) I.h]; exact mul_le_mul_of_nonneg_right he (hq.trans hqA)
      unfold A V₀
      nlinarith [mul_nonneg (mul_nonneg (show 0≤2*Ce+1 by linarith) (show 0≤logScale N^me by linarith)) (sq_nonneg I.h)]
    unfold priceColumn
    calc
      _ ≤ ∑ i∈Dᶜ.filter (fun i => c i=true),priceImpulseCap I E back (Z j) (Z i)*V₀ := by
        apply sum_le_sum
        intro i hi
        rw [hsym (Z i) (Z j)]
        exact mul_le_mul_of_nonneg_left (hAi i (mem_filter.mp hi).1) (hcap _ _).1
      _ ≤ ∑ i∈Dᶜ,priceImpulseCap I E back (Z j) (Z i)*V₀ :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => mul_nonneg (hcap _ _).1 hV₀
      _ ≤ (Cp*logScale N^2*Omega (E.ε N) I.h N)*V₀ := by rw [←sum_mul]; exact mul_le_mul_of_nonneg_right (hrows j hjD) hV₀
      _ = _ := by unfold V₀; rw [pow_add]; ring
end ChaosF.Proofs
