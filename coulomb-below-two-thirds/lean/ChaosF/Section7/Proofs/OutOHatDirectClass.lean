module

public import ChaosF.Section7.Proofs.OutOHatDirectCover
public import ChaosF.Section7.Proofs.ArrHatFinal
public import ChaosF.Section7.Proofs.ArrDirectThird
public import ChaosF.Section7.Proofs.ArrDirectProb
public import ChaosF.Section7.Proofs.OutODApply
public import ChaosF.Section7.Proofs.OutOGPoint

/-! # Direct boundary classes on the translated array -/

@[expose] public section
namespace ChaosF.Proofs

open Set MeasureTheory S6 S7 Classical
open scoped ENNReal

def out_o_hat_DB {n N : ℕ} (F : Pred) (L : Restart N) (Z : Config N)
    (y : Fin N → Fin N → ℝ → Pos) (κ C : ℝ)
    (S : Finset (Fin N)) (X : (Fin (n+2) → Phase) → ℝ) (M : ℝ) : Prop :=
  ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ U : Finset (Fin (n+2) → Fin N),
    (∀ e ∈ U, Function.Injective e ∧ (∀ i, e i ∈ S) ∧
      Fine F L false Z y κ z (Icc L.I.b L.T') (e 0) (e 1) ∧
      out_o_rad F L false Z (e 0) (e 1) ∈ Icc (scRdir N) ((N:ℝ)^6) ∧
      X (fun i => Z (e i)) ∈ Icc (scTau N^2) 1) →
    ∀ D : ℕ, (∀ v, (U.filter fun e => ∃ i, e i = v).card ≤ D) →
    charge N/z^2 * ∑ e∈U, out_o_direct F L false Z (e 0) (e 1) * X (fun i => Z (e i)) ≤ C*M*D

def out_o_hat_DBox {N : ℕ} (F : Pred) (L : Restart N) (Z : Config N)
    (S : Finset (Fin N)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, spd F L false Z i j ≤ 4*logScale N^2

private theorem out_o_hat_direct_visit {N : ℕ} {P : Prof} {Bs : ℕ → ℝ} {T pad Cf cf κ z A : ℝ}
    {F : Pred} {L : Restart N} {χ : ℝ → ℝ} (h : F.Setup L.I.a P Bs T pad Cf cf N)
    (ho : L.Ok F A) (Zh : Config N) (ξ : Fin N → Pos) (hξ : ∀ i, ‖ξ i‖ ≤ 1)
    (hρ : κ*z ≤ scRf N) (i j : Fin N) (hg : arr_hat_Guard F L Bs χ Zh i j)
    (hf : arr_hat_visit F L χ (κ*z) i j (Zh,ξ)) :
    ∃ t ∈ Icc L.I.b F.θ, ‖(F.rel L.I.a (shift Zh ξ) j i t).1‖ ≤ 20*scRf N := by
  obtain ⟨_,_,t,ht,hyt⟩ := hf
  let Z := shift Zh ξ
  let K := if F.mult L.I.a Z i j = 0 then 0 else Qhat F L χ Zh Z i j t
  have hRf : 0 ≤ scRf N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hK : ‖K‖ ≤ scRf N/2 := by
    unfold K
    split_ifs with hm
    · simpa only [norm_zero] using div_nonneg hRf (by norm_num : (0:ℝ) ≤ 2)
    · exact (hg.jets ⟨ξ,hξ,hm⟩ ξ hξ t ht).1
  let V := (F.dz L.I.a Z i j t).1
  let W := (F.rel L.I.a Z i j t).1
  have hvw : ‖V-W‖ ≤ 2*scRf N :=
    (cap_pred_rel_errors L.I.a Z P Bs T pad Cf cf h i j t
      ⟨ho.order.trans ht.1,ht.2.trans ho.stop⟩).1
  change ‖V+K‖ ≤ 1*(κ*z) at hyt
  have hv := norm_sub_le (V+K) K
  rw [add_sub_cancel_right] at hv
  have hw := (abs_le.mp (abs_norm_sub_norm_le W V)).1
  rw [norm_sub_rev W V] at hw
  refine ⟨t,⟨ht.1,ht.2.trans ho.stop⟩,?_⟩
  change ‖(F.E.φ t L.I.a (Z j)).1-(F.E.φ t L.I.a (Z i)).1‖ ≤ _
  rw [norm_sub_rev]
  change ‖W‖ ≤ _
  linarith only [hyt,hv,hw,hvw,hρ,hK,hRf,(abs_le.mp (abs_norm_sub_norm_le W V)).2,
    show ‖W-V‖ = ‖V-W‖ from norm_sub_rev _ _]

set_option maxHeartbeats 700000 in
theorem out_o_hat_direct_class (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0 < a) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m n₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), n₀ ≤ N →
      F.Setup L.I.a P Bs T pad Cf cf N → (∃ R, OutRestart P F L R) →
      ∀ (X : (Fin (n+2) → Phase) → ℝ) (M : ℝ),
      arr_DFactor N (RepulsiveChaos.markLaw F.E.f L.I.a) X M →
      F.OffGood N L.I.a a fun Zh ξ =>
        let Z := shift Zh ξ
        let y := arr_hat_y F L χ Zh Z
        ∃ O : Finset (Fin N), (O.card:ℝ) ≤ C*logScale N^m*likelihoodScale N ∧
          ∀ S : Finset (Fin N), (∀ i∈S, i ∉ O) → out_o_hat_DBox F L Z S →
            L.Outer → out_o_hat_DB F L Z y κ (C*logScale N^m) S X M := by
  have hκ₀ : 0 < κ := by linarith
  obtain ⟨B,hB,n₁,hgrid⟩ := arr_direct_grid
  obtain ⟨R,hR,n₂,hcover⟩ := out_o_hat_direct_cover P hP Bs T pad Cf cf κ hκ₀
  obtain ⟨A,hA,m,n₃,hclass⟩ := arr_hat_class P hP Bs T pad Cf cf κ χ hχ hκ n (a+1) (by linarith) 22 B 4
  obtain ⟨J,hJ,l,n₄,hguard⟩ := arr_hat_guarded P hP Bs T pad Cf cf κ χ hχ hκ (a+1) (by linarith)
  obtain ⟨n₅,hρ⟩ := tasm_pow_le κ (-565751) (-501919) (by norm_num)
  let C := A+J+2048*A*B*R
  let m' := m+l+8
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,m',n₁+n₂+n₃+n₄+n₅+3,?_⟩
  intro F N L hn h ho X M hx
  obtain ⟨K,hg,hcard,hpoly⟩ := hgrid N (by omega) _ h.env.beta
  let μ := RepulsiveChaos.markLaw F.E.f L.I.a
  have hR₀ : 0 < scRf N := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (show 0 < N by omega)) _
  have hu (p : ↥K) : scBf N / 4 ≤ p.val.1.2 := (hg.valid _ p.property).2.1.1
  have hmt (p : ↥K) : 0 < p.val.2.2 := (hg.valid _ p.property).2.2.2
  let r (p : ↥K) := max (scRf N) p.val.2.1
  choose V hV hmass htest using fun p : ↥K =>
    hcover F N L false (by omega) h ⟨_,ho.choose_spec.1⟩ (r p) p.val.1.2 (le_max_left _ _) (hu p)
  let Q (p : ↥K) (w : Fin (n+2) → Phase) := (∀ ξ : Pos, ‖ξ‖ ≤ 3 →
    ![w 0,((w 1).1+scRf N • ξ,(w 1).2)] ∈ V p) ∧ p.val.2.2 ≤ X w
  let Q' (p : ↥K) (w : Fin (n+2) → Phase) := ![w 0,w 1] ∈ V p ∧ p.val.2.2 ≤ X w
  let H (p : ↥K) := M/p.val.2.2*(R*(N:ℝ)^2*r p*scRf N^2*p.val.1.2^3)
  have hmeas : Measurable (fun w : Fin (n+2) → Phase => ![w 0,w 1]) := by
    apply measurable_pi_iff.mpr
    intro i
    fin_cases i
    · exact measurable_pi_apply _
    · exact measurable_pi_apply _
  have hQ' (p : ↥K) : MeasurableSet {w | Q' p w} := (hV p).preimage hmeas |>.inter (hx.2 _ (hmt p)).1
  have hshift (p : ↥K) (w) (ξ : Pos) (hξ : ‖ξ‖ ≤ 3) (hw : Q p w) :
      Q' p (Function.update w 1 ((w 1).1 + scRf N • ξ,(w 1).2)) := by
    refine ⟨?_,(hx.2 _ (hmt p)).2.1 w ξ hw.2⟩
    rw [Function.update_of_ne (zero_ne_one : (0:Fin (n+2)) ≠ 1),Function.update_self]
    exact hw.1 ξ hξ
  have hM := hx.1
  have hH (p : ↥K) : 0 ≤ H p := by
    have h₁ := hx.1
    have h₂ := (arr_dvalid_pos h.two (F:=F)
      ⟨(hg.valid _ p.property).1,hu p,(hg.valid _ p.property).2.2.1,hmt p⟩).2.1
    have h₃ : 0 < r p := hR₀.trans_le (le_max_left _ _)
    exact mul_nonneg (div_nonneg hM (hmt p).le)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hR.le (by positivity))
        h₃.le) (sq_nonneg _)) (pow_nonneg h₂.le _))
  have hc := hclass F N L (by omega) h ho (↥K)
      (by simpa only [Fintype.card_coe] using hpoly)
      (by simpa only [Fintype.card_coe] using hcard) Q Q' H (fun p =>
    ⟨hQ' p,hshift p,hH p,(mul_le_mul_of_nonneg_left
      (measure_mono (show arr_probe_coarse N F L.I.a L.I.b L.T' (Q' p) ⊆
        {w | ![w 0,w 1] ∈ V p ∧ p.val.2.2 ≤ X w} from fun w hw =>
          (show Q' p w ∧ _ from hw).1)) bot_le).trans
      (arr_factor_bound hx (hmt p) (hV p) (hmass p))⟩)
  have hj := hguard F N L (by omega) h ho
  have hp := (tut_log_le_p N (by omega)).2
  refine arr_hat_mono (arr_hat_inter hp hc hj) ?_
  intro Zh ξ hZ
  let Z := shift Zh ξ
  let y := arr_hat_y F L χ Zh Z
  obtain ⟨O₁,hO₁,hcount⟩ := hZ.1
  obtain ⟨O₂,hO₂,hξ,hvisit⟩ := hZ.2
  have hlog := st_logScale_one h.two
  have hlog' := (tasm_logScale N (by omega)).2.1
  have hlog₀ := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by omega))
  have hp₀ := zero_le_one.trans hp
  refine ⟨O₁ ∪ O₂,?_ ,?_⟩
  · have h₁ := hO₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ hlog₀ hlog' m).trans (pow_le_pow_right₀ hlog (show m ≤ m' by unfold m'; omega))) hA.le) hp₀)
    have h₂ := hO₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hlog (show l ≤ m' by unfold m'; omega)) hJ.le) hp₀)
    have h₃ : ((O₁ ∪ O₂).card:ℝ) ≤ O₁.card+O₂.card := by exact_mod_cast Finset.card_union_le O₁ O₂
    have h₄ : A+J ≤ C := le_add_of_nonneg_right (by positivity)
    have h₅ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₄ (by positivity : 0 ≤ logScale N^m')) hp₀
    linarith only [h₁,h₂,h₃,h₅]
  intro S hs hbox houter z hz U hU D hdeg
  let s (e : Fin (n+2) → Fin N) := spd F L false Z (e 0) (e 1)
  let d (e : Fin (n+2) → Fin N) := out_o_rad F L false Z (e 0) (e 1)
  let v (e : Fin (n+2) → Fin N) := X fun i => Z (e i)
  have hspeed (e) (he : e ∈ U) : s e ∈ Icc (scBf N/2) (4*logScale N^2) :=
    ⟨(hU e he).2.2.1.2.1,hbox _ ((hU e he).2.1 0) _ ((hU e he).2.1 1)⟩
  have hspeed₀ (e) (he : e ∈ U) : 0 ≤ s e := (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) (by norm_num)).trans
    (hspeed e he).1
  refine (arr_direct_sum h.two hg hz (mul_nonneg (show 0 ≤ A*(4*R) by positivity) (Nat.cast_nonneg D)) hx.1
    U s d v s hspeed (fun e he => (hU e he).2.2.2.1) (fun e he => (hU e he).2.2.2.2)
    (fun e he => by linarith only [hspeed₀ e he]) ?_).trans ?_
  · intro p hp'
    let U' := U.filter fun e => arr_DBin p z (s e) (d e) (v e)
    by_cases hr : scRf N ≤ p.2.1
    swap
    · have hE : U' = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        exact hr ((out_o_G_rr h.two L houter).trans ((le_max_left _ _).trans (Finset.mem_filter.mp he).2.2.2.1.1))
      change (U'.card:ℝ) ≤ _
      rw [hE,Finset.card_empty,Nat.cast_zero]
      have hd := arr_dvalid_pos h.two (F:=F)
        ⟨(hg.valid p hp').1,(hg.valid p hp').2.1.1,(hg.valid p hp').2.2.1,(hg.valid p hp').2.2.2⟩
      exact mul_nonneg (by positivity) (mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) hd.2.2.1.le)
          (pow_nonneg hd.2.1.le _)) (div_nonneg hM hd.2.2.2.le))
    obtain ⟨z',hz',hz₀,hzz,hzupper,hzρ⟩ := tasm_shell F.E N (by omega) p.1.1 (hg.valid p hp').1
    have hcnt := hcount ⟨p,hp'⟩ z' hz' U'
      (fun e he i hO => hs _ ((hU e (Finset.mem_filter.mp he).1).2.1 i) (Finset.mem_union_left _ hO))
      (fun e he => by
        obtain ⟨he₀,hbin⟩ := Finset.mem_filter.mp he
        obtain ⟨hei,hem,hf,_,_⟩ := hU e he₀
        have havoid (i) : e i ∉ O₂ := fun hO => hs _ (hem i) (Finset.mem_union_right _ hO)
        have hzp := hz.2
        obtain ⟨hguard',hf'⟩ := hvisit z hzp _ (havoid 0) _ (havoid 1) hf
        have hnear := out_o_hat_direct_visit h ho.choose_spec.1 Zh ξ hξ
          ((mul_le_mul_of_nonneg_left hz.2 hκ₀.le).trans (hρ N (by omega))) (e 1) (e 0) hguard' hf'
        obtain ⟨hne,hspeed',t,ht,hfine⟩ := hf
        have hzle := hbin.1.1.trans hzz
        refine ⟨hei,⟨hne,hspeed',t,ht,hfine.trans (mul_le_mul_of_nonneg_left hzle hκ₀.le)⟩,?_,hbin.2.2.2.1⟩
        exact htest ⟨p,hp'⟩ Z (e 0) (e 1) hbin.2.1
          ((le_max_right _ _).trans (hbin.2.2.1.1.trans (le_max_right _ _))) hnear)
      D (fun i => (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans (hdeg i))
    refine hcnt.trans ?_
    have heq : (p.1.1/scRf N)^2*H ⟨p,hp'⟩ = R*arr_DMass N p M := by
      unfold H r arr_DMass
      dsimp only
      rw [max_eq_right hr]
      field_simp
    have hH₀ := hH ⟨p,hp'⟩
    have hle : (z'/scRf N)^2 ≤ (2*p.1.1/scRf N)^2 :=
      pow_le_pow_left₀ (div_nonneg (hz₀.trans_le hzz).le hR₀.le)
        (div_le_div_of_nonneg_right hzupper hR₀.le) 2
    calc
      _ ≤ A*((2*p.1.1/scRf N)^2*H ⟨p,hp'⟩)*D := by gcongr
      _ = A*(4*R)*D*arr_DMass N p M := by
        rw [show (2*p.1.1/scRf N)^2 = 4*(p.1.1/scRf N)^2 by ring]
        linear_combination A*4*D * heq
  · have hK : (K.card:ℝ) ≤ B*logScale N^4 :=
      hcard.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog₀ hlog' 4) hB.le)
    have hM := hx.1
    calc
      _ ≤ (B*logScale N^4)*(512*(A*(4*R)*D)*logScale N^4*M) := by gcongr
      _ = (2048*A*B*R)*logScale N^(8:ℕ)*M*D := by ring
      _ ≤ (C*logScale N^m')*M*D := by
        gcongr
        · exact le_add_of_nonneg_left (by positivity)
        · unfold m'; omega

end ChaosF.Proofs
