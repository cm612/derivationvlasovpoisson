module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section4.Proofs.PriceDyad
public import ChaosF.Section2.Proofs.ImpRows
public import ChaosF.Section2.Proofs.ImpGen
public import ChaosF.Section4.Proofs.MissContinuous

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

theorem price_step_ends {N : ℕ} {I : Step N} {T : ℝ} (ht : I.InTime T) (back : Bool) :
    I.from' back∈Set.Icc 0 T ∧ I.to' back∈Set.Icc 0 T ∧
    uIcc (I.from' back) (I.to' back)=Set.Icc I.a I.b ∧
    |I.to' back-I.from' back|≤I.h := by
  have ha : I.a∈Set.Icc 0 T := ⟨ht.start,ht.order.trans ht.stop⟩
  have hb : I.b∈Set.Icc 0 T := ⟨ht.start.trans ht.order,ht.stop⟩
  cases back
  · simp [Step.from',Step.to',ha,hb,uIcc_of_le ht.order,abs_of_nonneg (sub_nonneg.mpr ht.order),ht.length]
  · simp [Step.from',Step.to',ha,hb,uIcc_of_ge ht.order,abs_of_nonpos (sub_nonpos.mpr ht.order),neg_sub,ht.length]

noncomputable def priceExtRow {N : ℕ} (I : Step N) (E : Env) (χ : ℝ → ℝ)
    (R : ℝ) (back : Bool) (S : Finset (Fin N)) (Z : Config N) (t : ℝ) (i : Fin N) : Pos :=
  let v := ro_cl (I.from' back) (I.to' back) t
  outRow (outForce χ E.ζ (E.ε N) R) E.f v (fun j => I.path E back v (Z j)) S i

noncomputable def priceExtS {N : ℕ} (I : Step N) (E : Env) (χ : ℝ → ℝ)
    (R : ℝ) (back : Bool) (S : Finset (Fin N)) (Z : Config N) (i : Fin N) :=
    priceDyadS (priceExtRow I E χ R back S Z) ((N:ℝ)^5) (I.from' back) (I.to' back) (iu_n N) i

theorem price_ext_row_meas {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (R : ℝ) (hR : 0<R) (he : 0<E.ε N) (back : Bool) (S : Finset (Fin N)) (i : Fin N) :
    Measurable (fun p : Config N × ℝ => priceExtRow I E χ R back S p.1 p.2 i) := by
  obtain ⟨ha,hb,_,_⟩ := price_step_ends ht back
  let k := ro_cl (I.from' back) (I.to' back)
  have hφ := ro_joint hE.flow hE.data.pad_pos ha hb
  have hpath (j : Fin N) : Continuous (fun p : Config N × ℝ => I.path E back (k p.2) (p.1 j)) :=
    hφ.comp (continuous_snd.prodMk ((continuous_apply j).comp continuous_fst))
  have hEcont := dns_reference_clamped_field hE.data k (ro_cont _ _)
    (fun t => iv_mem hE.data.pad_pos (ro_mem_Icc ha hb t))
  have hfield : Continuous (fun p : Config N × ℝ => RepulsiveChaos.E E.f (k p.2) (I.path E back (k p.2) (p.1 i)).1) :=
    hEcont.comp (continuous_snd.prodMk (hpath i).fst)
  have hK := miss_out_cont χ E.ζ hχ hE.cut (E.ε N) R he hR
  unfold priceExtRow outRow
  apply Finset.measurable_sum
  intro j hj
  exact (((hK.comp ((hpath i).fst.sub (hpath j).fst)).const_smul (charge N)).sub (hfield.const_smul (((N:ℝ)-1)⁻¹))).measurable

theorem price_ext_s_meas {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (R : ℝ) (hR : 0<R) (he : 0<E.ε N) (back : Bool) (S : Finset (Fin N)) (i : Fin N) :
    Measurable (fun Z : Config N => priceExtS I E χ R back S Z i) :=
  price_dyad_meas _ (fun j => price_ext_row_meas I E hE ht χ hχ R hR he back S j) _ _ _ _ i

theorem price_ext_s_dep {N : ℕ} (I : Step N) (E : Env) (χ : ℝ → ℝ) (R : ℝ)
    (back : Bool) (S : Finset (Fin N)) (Z Z' : Config N)
    (hZ : ∀ i∈S,Z i=Z' i) (i : Fin N) (hi : i∈S) :
    priceExtS I E χ R back S Z i=priceExtS I E χ R back S Z' i := by
  have hrow (t : ℝ) : priceExtRow I E χ R back S Z t i=priceExtRow I E χ R back S Z' t i := by
    unfold priceExtRow outRow
    dsimp only
    rw [hZ i hi]
    apply sum_congr rfl
    intro j hj
    rw [hZ j (mem_of_mem_erase hj)]
  unfold priceExtS priceDyadS
  simp_rw [hrow]

theorem price_ext_s_nonneg {N : ℕ} (I : Step N) (E : Env) (χ : ℝ → ℝ) (R : ℝ)
    (back : Bool) (S : Finset (Fin N)) (Z : Config N) (i : Fin N) :
    0≤priceExtS I E χ R back S Z i := price_dyad_nonneg _ _ _ _ _ (by positivity) _

theorem price_ext_imp_eq {N : ℕ} (I : Step N) (E : Env) (χ : ℝ → ℝ) {T : ℝ}
    (ht : I.InTime T) (R : ℝ) (back : Bool) (S : Finset (Fin N)) (Z : Config N)
    (i : Fin N) (t : ℝ) (ht₁ : t∈Set.Icc I.a I.b) :
    I.extImp E χ R back Z S t i =
      impulseVec I.h (I.from' back) t (fun u => priceExtRow I E χ R back S Z u i) := by
  have hu := (price_step_ends ht back).2.2.1
  have hsub : uIcc (I.from' back) t⊆uIcc (I.from' back) (I.to' back) :=
    uIcc_subset_uIcc left_mem_uIcc (hu.symm ▸ ht₁)
  unfold Step.extImp impulseVec
  congr 1
  · apply intervalIntegral.integral_congr
    intro v hv
    simp [priceExtRow,ro_id (hsub hv)]
  · apply intervalIntegral.integral_congr
    intro v hv
    simp [priceExtRow,ro_id (hsub hv)]

end ChaosF.Proofs
