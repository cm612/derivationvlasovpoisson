module
public import ChaosF.Section4.Proofs.PriceColourTest
public import ChaosF.Section4.Proofs.PriceExteriorUniformFinal

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Finset Classical
set_option backward.isDefEq.respectTransparency false

/-- The signed exterior impulse is additive in its sources. The colour
average is applied to the vector before taking its norm or time bound. -/
theorem price_ext_linear {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hN : 2≤N) (hh : 0<I.h)
    (hbig : 32+2*Cf≤(N:ℝ)) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (R : ℝ) (hR : 0<R) (hRN : (N:ℝ)⁻¹≤R) (he : 0<E.ε N) (back : Bool)
    (Z : Config N) (S : Finset (Fin N)) (i : Fin N) (t : ℝ) (ht₁ : t∈Set.Icc I.a I.b) :
    I.extImp E χ R back Z S t i=∑ j∈S.erase i,I.extImp E χ R back Z {j} t i := by
  obtain ⟨ha,hb,htime,hlen⟩ := price_step_ends ht back
  simp_rw [price_ext_imp_eq I E χ ht R back _ Z i t ht₁]
  let s := I.from' back
  let g := fun j v => priceExtRow I E χ R back {j} Z v i
  have heq (v : ℝ) : priceExtRow I E χ R back S Z v i=∑ j∈S.erase i,g j v := by
    unfold g priceExtRow outRow
    apply sum_congr rfl
    intro j hj
    have hji := ne_of_mem_erase hj
    simp [hji,hji.symm]
  have hgm (j : Fin N) : Measurable (g j) := by
    unfold g priceExtRow Step.path
    exact ro_row_meas hχ hE.cut hE.data hE.flow ha hb (d:=R) he Z {j} i
  have hgb (j : Fin N) (v : ℝ) : ‖g j v‖≤(N:ℝ)^5 :=
    price_ext_row_bound I E hE ht hN hbig χ hχ R hR hRN he back {j} Z i v
  have hgI (j : Fin N) : IntervalIntegrable (g j) volume s t := ig_ii (hgm j) (fun v _ => hgb j v)
  have hgI' (j : Fin N) : IntervalIntegrable (fun v => ((t-v)/I.h) • g j v) volume s t := by
    apply ig_ii (((measurable_const.sub measurable_id).div_const I.h).smul (hgm j))
    intro v hv
    change ‖((t-v)/I.h) • g j v‖≤(N:ℝ)^5
    rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos hh]
    have hsub : uIcc s t⊆uIcc s (I.to' back) := uIcc_subset_uIcc left_mem_uIcc (htime.symm ▸ ht₁)
    have ht' : t∈uIcc s (I.to' back) := htime.symm ▸ ht₁
    have hw : |t-v|/I.h≤1 := (div_le_one hh).mpr ((ig_dist ht' (hsub hv)).trans hlen)
    exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans (hgb j v)
  unfold impulseVec
  apply Prod.ext
  · change (∫ v in s..t, ((t-v)/I.h) • priceExtRow I E χ R back S Z v i) = _
    have hf (v : ℝ) : ((t-v)/I.h) • priceExtRow I E χ R back S Z v i = ∑ j∈S.erase i,((t-v)/I.h) • g j v := by rw [heq,smul_sum]
    simp_rw [hf]
    rw [intervalIntegral.integral_finsetSum (fun j _ => hgI' j)]
    rw [Prod.fst_sum]
  · change (∫ v in s..t,priceExtRow I E χ R back S Z v i)=_
    simp_rw [heq]
    rw [intervalIntegral.integral_finsetSum (fun j _ => hgI j)]
    rw [Prod.snd_sum]

/-- Chosen pair impulse bound from the full colour average. For i=j
use the deterministic polynomial bound instead. -/
theorem price_ext_colour_bound {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hN : 3≤N) (hh : 0<I.h)
    (hbig : 32+2*Cf≤(N:ℝ)) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (R : ℝ) (hR : 0<R) (hRN : (N:ℝ)⁻¹≤R) (he : 0<E.ε N) (back : Bool)
    (Z : Config N) (i j : Fin N) (hij : i≠j) (t : ℝ) (ht₁ : t∈Set.Icc I.a I.b) :
    ‖I.extImp E χ R back Z ((univ.erase i).erase j) t i‖≤
      priceColourS (fun c l => priceExtS I E χ R back (priceFirst c) Z l) i j := by
  let F := fun k => I.extImp E χ R back Z {k} t i
  have heq : ((univ.erase i).erase j).erase i=(univ.erase i).erase j := by ext k; simp [and_assoc,and_comm]
  rw [price_ext_linear I E hE ht (by omega) hh hbig χ hχ R hR hRN he back Z _ i t ht₁,heq]
  change ‖∑ k∈(univ.erase i).erase j,F k‖≤_
  unfold priceColourS
  apply price_colour_vector hN i j hij F
  intro c hi hj
  have hset : (univ.erase i).filter (fun k => c k=true)=(priceFirst c).erase i := by
    ext k; simp [priceFirst,and_comm]
  rw [hset,←price_ext_linear I E hE ht (by omega) hh hbig χ hχ R hR hRN he back Z (priceFirst c) i t ht₁]
  exact (price_ext_uniform I E hE ht (by omega) hh hbig χ hχ R hR hRN he back (priceFirst c) Z).1 i t ht₁
end ChaosF.Proofs
