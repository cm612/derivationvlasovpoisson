module

public import ChaosF.Section7.Proofs.OutImpPair
public import ChaosF.Section7.Proofs.OutLongSmall

/-! # Tail sum on receivers isolated from omitted sources -/

@[expose] public section
namespace ChaosF.Proofs
open Set Finset S7

theorem out_imp_tail {N : ℕ} (hN : 2 ≤ N) (I : Step N) (E : Env) (b : Bool)
    (Z : Config N) (S : Finset (Fin N)) (i : Fin N) (hi : i ∈ S)
    (Λ : ℝ) (hΛ : 0 ≤ Λ) (hh : I.h = sch1 N) (hd : I.d ≤ scD N)
    (htest : SmallTests E I b Λ S Z)
    (hout : ∀ k, k ∉ S → I.h ≤ I.pr E b (Z i) (Z k))
    (X : Phase → Phase → Pos)
    (hX : ∀ z w : Phase,
      let y := max (scD N) (I.pr E b z w)
      let u := max (y / I.h) ‖z.2-w.2‖
      ‖X z w‖ ≤ 512 * (charge N / (y*u))) :
    (∑ k ∈ (univ.erase i).filter (fun k =>
      512 * (I.h*scD N) / likelihoodScale N < ‖X (Z i) (Z k)‖), ‖X (Z i) (Z k)‖) ≤
        512 * (144 * logScale N^2 * (Λ * (1025 * (I.h*scD N)))) := by
  let A := (univ.erase i).filter (fun k =>
    512 * (I.h*scD N) / likelihoodScale N < ‖X (Z i) (Z k)‖)
  obtain ⟨hD,_,hDh,_,_,hp⟩ := out_imp_scales hN hh
  have hh₀ := hD.trans_le hDh
  let y := fun k => max (scD N) (I.pr E b (Z i) (Z k))
  let u := fun k => max (y k / I.h) ‖(Z i).2-(Z k).2‖
  have hy (k) : 0 < y k := hD.trans_le (le_max_left _ _)
  have hu (k) : 0 < u k := (div_pos (hy k) hh₀).trans_le (le_max_left _ _)
  have hs (k) (hk : k ∈ A) : y k * u k < scD N := by
    have hb : 512 * (I.h * scD N) / likelihoodScale N < 512 * (charge N / (y k*u k)) :=
      lt_of_lt_of_le (mem_filter.mp hk).2 (hX _ _)
    have hP : 0 < likelihoodScale N := by unfold likelihoodScale; positivity
    rw [← mul_div_assoc 512 (charge N),div_lt_div_iff₀ hP (mul_pos (hy k) (hu k))] at hb
    by_contra! h
    have hg := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 512*(I.h*scD N))
    linarith only [hb,hp,hg]
  have hA : A ⊆ S.erase i := by
    intro k hk
    refine mem_erase.mpr ⟨ne_of_mem_erase (mem_filter.mp hk).1,?_⟩
    by_contra h
    have hle : I.h ≤ y k := (hout k h).trans (le_max_right _ _)
    have h1 : 1 ≤ u k := ((one_le_div hh₀).mpr hle).trans (le_max_left _ _)
    exact (hs k hk).not_ge ((le_max_left _ _).trans (le_mul_of_one_le_right (hy k).le h1))
  refine (sum_le_sum (s:=A) (fun k _ => hX (Z i) (Z k))).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (out_imp_discard hN I E b Z S A i hi hA Λ hΛ hh hd htest hs)
    (by norm_num)

end ChaosF.Proofs
