module

public import ChaosF.Section4.Proofs.SttXa
public import ChaosF.Section4.Proofs.SttH

/-! # `signed_to_triple`, P6 (second part): power counts, the reduction to pair sums, the near square sum -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory Finset Classical
open ChaosF ChaosF.S4

variable {N : ℕ}

/-- `∑_{j near i} U_ij`. -/
noncomputable def stt_extPn (I : Step N) (E : Env) (back : Bool) (S : Finset (Fin N)) (z : Config N) (i : Fin N) : ℝ :=
  ∑ j∈(S.erase i).filter (fun j => I.near E back (z i) (z j)), I.h*I.pb E back (z i) (z j)/I.pr E back (z i) (z j)

/-- The row of `B^+`. -/
noncomputable def stt_extRf (I : Step N) (E : Env) (back : Bool) (S : Finset (Fin N)) (z : Config N) (i : Fin N) : ℝ :=
  ∑ j∈S.erase i, I.Bker E back (dPlus I.h N) (z i) (z j)

lemma stt_ext_pr_ge (I : Step N) (E : Env) (hab : I.a≤I.b) (back : Bool) (z z' : Phase) : E.ε N≤I.pr E back z z' := by
  unfold Step.pr
  refine le_csInf (Set.Nonempty.image _ ⟨I.a,le_rfl,hab⟩) ?_
  rintro _ ⟨u,_,rfl⟩
  exact le_max_left _ _

/-- The four power counts of P6. -/
lemma stt_ext_scales {β : ℝ} (hβ : BetaRange β) {N : ℕ} (hN : 1 ≤ N) :
    charge N / Step.dFlat N ^ 3 * scH N ^ 4 / coreRadius β N ≤ likelihoodScale N * scH N * (N:ℝ) ^ (-(800 * eta)) ∧
    Omega (coreRadius β N) (scH N) N * (charge N / scd N ^ 2 + scH N) ≤ 4 * (N:ℝ) ^ (-(800 * eta)) ∧
    scH N ^ 4 * (charge N / Step.dFlat N ^ 3) * Real.sqrt (scH N * N) ≤ scH N * (N:ℝ) ^ (-(800 * eta)) ∧
    scH N ^ 2 * (charge N / scd N ^ 3) * (charge N / scd N ^ 2 + scH N) ≤ 2 * (N:ℝ) ^ (-(800 * eta)) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hmono {a b : ℝ} (h : a ≤ b) : (N:ℝ) ^ a ≤ (N:ℝ) ^ b := Real.rpow_le_rpow_of_exponent_le hn1 h
  have hH : scH N = (N:ℝ) ^ (-(260880 / 1000000) : ℝ) := by
    unfold scH powScale; congr 1; norm_num [eta]
  have hd : scd N = (N:ℝ) ^ (-(370559 / 1000000) : ℝ) := by
    unfold scd powScale; congr 1; norm_num [eta]
  have hf : Step.dFlat N = (N:ℝ) ^ (-(378559 / 1000000) : ℝ) := by
    unfold Step.dFlat scd powScale
    rw [← Real.rpow_add hn]; congr 1; norm_num [eta]
  have hl : likelihoodScale N = (N:ℝ) ^ (100315 / 1000000 : ℝ) := by
    unfold likelihoodScale; congr 1; norm_num [eta]
  have hq : charge N = (N:ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; rfl
  have he : coreRadius β N = (N:ℝ) ^ (-β) := rfl
  have h800 : (800 * eta : ℝ) = 8 / 10000 := by norm_num [eta]
  have hsum : charge N / scd N ^ 2 + scH N ≤ 2 * (N:ℝ) ^ (-(2588 / 10000) : ℝ) := by
    have h1 : charge N / scd N ^ 2 ≤ (N:ℝ) ^ (-(2588 / 10000) : ℝ) := by
      rw [hq, hd, ← Real.rpow_natCast, ← Real.rpow_mul hn.le, ← Real.rpow_sub hn]
      exact hmono (by norm_num)
    have h2 : scH N ≤ (N:ℝ) ^ (-(2588 / 10000) : ℝ) := by rw [hH]; exact hmono (by norm_num)
    linarith
  have hsum0 : 0 ≤ charge N / scd N ^ 2 + scH N := by rw [hq, hd, hH]; positivity
  have hOm : Omega (coreRadius β N) (scH N) N ≤ 2 * (N:ℝ) ^ (2574 / 10000 : ℝ) := by
    unfold Omega
    have h2 : (scH N ^ 5 * charge N ^ 2 / (likelihoodScale N * coreRadius β N ^ 6)) ^ (1 / 4 : ℝ) ≤
        (N:ℝ) ^ (2574 / 10000 : ℝ) := by
      rw [hq, he, hl, hH]
      simp only [← Real.rpow_natCast, ← Real.rpow_mul hn.le]
      rw [← Real.rpow_add hn, ← Real.rpow_add hn, ← Real.rpow_sub hn, ← Real.rpow_mul hn.le]
      refine hmono ?_
      push_cast
      linarith [hβ.2]
    have h3 : 1 ≤ (N:ℝ) ^ (2574 / 10000 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
    linarith
  rw [h800]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hq, hf, hH, he, hl]
    simp only [← Real.rpow_natCast, ← Real.rpow_mul hn.le]
    rw [← Real.rpow_sub hn, ← Real.rpow_add hn, ← Real.rpow_sub hn, ← Real.rpow_add hn, ← Real.rpow_add hn]
    refine hmono ?_
    push_cast
    linarith [hβ.2]
  · refine (mul_le_mul hOm hsum hsum0 (by positivity)).trans ?_
    have e : (N:ℝ) ^ (2574 / 10000 : ℝ) * (N:ℝ) ^ (-(2588 / 10000) : ℝ) ≤ (N:ℝ) ^ (-(8 / 10000) : ℝ) := by
      rw [← Real.rpow_add hn]; exact hmono (by norm_num)
    calc _ = 4 * ((N:ℝ) ^ (2574 / 10000 : ℝ) * (N:ℝ) ^ (-(2588 / 10000) : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left e (by norm_num)
  · have hs : Real.sqrt (scH N * N) = (N:ℝ) ^ ((-(260880 / 1000000) + 1) * (1 / 2) : ℝ) := by
      rw [Real.sqrt_eq_rpow, hH, ← Real.rpow_add_one hn.ne', ← Real.rpow_mul hn.le]
    rw [hs, hq, hf, hH]
    simp only [← Real.rpow_natCast, ← Real.rpow_mul hn.le]
    rw [← Real.rpow_sub hn, ← Real.rpow_add hn, ← Real.rpow_add hn, ← Real.rpow_add hn]
    refine hmono ?_
    push_cast
    norm_num
  · have h1 : scH N ^ 2 * (charge N / scd N ^ 3) ≤ (N:ℝ) ^ (-(4 / 10) : ℝ) := by
      rw [hq, hd, hH]
      simp only [← Real.rpow_natCast, ← Real.rpow_mul hn.le]
      rw [← Real.rpow_sub hn, ← Real.rpow_add hn]
      refine hmono ?_
      push_cast
      norm_num
    refine (mul_le_mul h1 hsum hsum0 (by positivity)).trans ?_
    have e : (N:ℝ) ^ (-(4 / 10) : ℝ) * (2 * (N:ℝ) ^ (-(2588 / 10000) : ℝ)) =
        2 * (N:ℝ) ^ (-(6588 / 10000) : ℝ) := by
      rw [show (-(6588 / 10000) : ℝ) = -(4 / 10) + -(2588 / 10000) by norm_num, Real.rpow_add hn]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (hmono (by norm_num)) (by norm_num)

set_option maxHeartbeats 600000 in
/-- **The reduction**: the exterior term is bounded by the near and far pair sums against `T_i + D_i`. -/
theorem stt_ext_sum (I : Step N) (E : Env) (Z : ℝ → Config N) {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (hZ : E.Solution Z)
    (ht' : I.InTime E.T) (hh : 0<I.h) (hd : 0<I.d) (he : 0<E.ε N) (heR : E.ε N≤dPlus I.h N) (hRpos : 0<dPlus I.h N)
    (hN2 : 2≤N) {χ : ℝ → ℝ} (hχ : RadialCutoff χ)
    (hf : 0<Step.dFlat N) (hfd : Step.dFlat N≤I.d)
    (Cs : ℝ) (hCs : 0<Cs)
    (hsec : ∀ x y : Pos, ‖outForce χ E.ζ (E.ε N) (Step.dFlat N) x-outForce χ E.ζ (E.ε N) (Step.dFlat N) y‖≤
      Cs*‖x-y‖*((max (Step.dFlat N) ‖x‖^3)⁻¹+(max (Step.dFlat N) ‖y‖^3)⁻¹))
    {δ Λ : ℝ} {m₁ : ℕ} {S₀ S'' : Finset (Fin N)} (hcl : I.IsContactList E Z δ Λ m₁ S₀) (back : Bool) (s : Fin N → ℝ)
    (hs : ∀ i∈S₀,∀ t∈Icc I.a I.b,‖I.dev E Z back t i‖≤s i) (hS'S : S''⊆S₀)
    (hspeed : ∀ i∈S₀,‖(Z (I.from' back) i).2‖≤logScale N^2)
    (CH : ℝ) (hCH : 0<CH)
    (hHb : ∀ (i j : Fin N) (w : ℝ → Pos), ContinuousOn w (Icc I.a I.b) → ∀ B : ℝ → ℝ, ContinuousOn B (Icc I.a I.b) →
      (∀ t∈Icc I.a I.b,‖w t‖≤B t) →
      |∫ t in I.a..I.b, Step.Hform N E χ (nearK E χ N) (stt_r E N) t (I.path E back t (Z (I.from' back) i))
          (I.path E back t (Z (I.from' back) j)) (w t)|≤
        CH*powScale 1 N*∫ t in I.a..I.b, B t*
          (charge N/max (E.ε N) ‖(I.path E back t (Z (I.from' back) i)).1-(I.path E back t (Z (I.from' back) j)).1‖^3))
    (hdwell : ∀ z z' : Phase, ‖z.2‖≤logScale N^2 → ‖z'.2‖≤logScale N^2 →
      (∫ v in Icc I.a I.b,charge N/(ratioRho I E back z z' v)^2)≤16*I.pb E back z z') :
    |stt_tExt χ N E Z I back S''|≤CH*powScale 1 N*(
      16*(∑ i∈S'',stt_extM I E χ Z back S₀ s Cs i*stt_extPn I E back S₀ (Z (I.from' back)) i)+
      I.h^2*(∑ i∈S'',stt_extM I E χ Z back S₀ s Cs i*stt_extRf I E back S₀ (Z (I.from' back)) i)) := by
  classical
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  set z := Z (I.from' back) with hz
  have hq : 0≤charge N := by unfold charge; positivity
  set T' : Fin N → ℝ := fun i => Cs*I.h^2*(∑ k∈S₀,squareKernel (stt_flat I (Step.dFlat N)) E Z back i k*(s i+s k)) with hT'
  set D : Fin N → ℝ := fun i => I.miss E Z (outForce χ E.ζ (E.ε N) I.d) back S₀ i with hDd
  change _ ≤ CH*powScale 1 N*(16*(∑ i∈S'',(T' i+D i)*stt_extPn I E back S₀ z i)+
      I.h^2*(∑ i∈S'',(T' i+D i)*stt_extRf I E back S₀ z i))
  unfold stt_extPn stt_extRf
  have hflat : (stt_flat I (Step.dFlat N)).InTime E.T := ⟨ht'.start,ht'.order,ht'.stop,ht'.length⟩
  have hK0 (i k : Fin N) : 0≤squareKernel (stt_flat I (Step.dFlat N)) E Z back i k :=
    square_kernel_nonneg _ E Z hflat hh hf back i k
  have hs0 (i : Fin N) (hi : i∈S₀) : 0≤s i := (norm_nonneg _).trans (hs i hi I.a ⟨le_rfl,ht'.order⟩)
  have hT0 (i : Fin N) (hi : i∈S₀) : 0≤T' i := mul_nonneg (by positivity)
    (sum_nonneg fun k hk => mul_nonneg (hK0 i k) (add_nonneg (hs0 i hi) (hs0 k hk)))
  have hD0 (i : Fin N) : 0≤D i := by
    unfold D Step.miss
    exact sum_nonneg fun k _ => intervalIntegral.integral_nonneg ht'.order fun u _ => mul_nonneg hq (norm_nonneg _)
  set P := fun i j : Fin N => I.near E back (z i) (z j) with hPd
  set U := fun i j : Fin N => I.h*I.pb E back (z i) (z j)/I.pr E back (z i) (z j) with hUd
  set B := fun i j : Fin N => I.Bker E back (dPlus I.h N) (z i) (z j) with hBd
  obtain ⟨_,hBp,_⟩ := far_B_basic I E hE ht' hh (dPlus I.h N) hRpos back
  -- the pair quantities
  have hr (i j : Fin N) : E.ε N≤I.pr E back (z i) (z j) := by
    unfold Step.pr
    refine le_csInf (Set.Nonempty.image _ ⟨I.a,le_rfl,ht'.order⟩) ?_
    rintro _ ⟨u,_,rfl⟩
    exact le_max_left _ _
  have hr0 (i j : Fin N) : 0<I.pr E back (z i) (z j) := he.trans_le (hr i j)
  have hrρ (i j : Fin N) (u : ℝ) (hu : u∈Icc I.a I.b) :
      I.pr E back (z i) (z j)≤max (E.ε N) ‖(I.path E back u (z i)).1-(I.path E back u (z j)).1‖ := by
    unfold Step.pr
    refine csInf_le ⟨E.ε N,?_⟩ ⟨u,hu,rfl⟩
    rintro _ ⟨v,_,rfl⟩
    exact le_max_left _ _
  have hu0 (i j : Fin N) : 0<I.pu E back (z i) (z j) :=
    lt_of_lt_of_le (div_pos (hr0 i j) hh) (le_max_right _ _)
  have hb0 (i j : Fin N) : 0≤I.pb E back (z i) (z j) := div_nonneg hq (mul_nonneg (hr0 i j).le (hu0 i j).le)
  have hU0 (i j : Fin N) : 0≤U i j := div_nonneg (mul_nonneg hh.le (hb0 i j)) (hr0 i j).le
  have hcontρ (i j : Fin N) (R' : ℝ) (hR' : 0<R') (n : ℕ) : ContinuousOn
      (fun u => (max R' ‖(I.path E back u (z i)).1-(I.path E back u (z j)).1‖^n)⁻¹) (Icc I.a I.b) :=
    ((stt_dist_cont hE I ht' Z back i j R').pow n).inv₀ fun u _ => pow_ne_zero _ (lt_of_lt_of_le hR' (le_max_left _ _)).ne'
  have hq3 (i j : Fin N) : ContinuousOn
      (fun u => charge N/max (E.ε N) ‖(I.path E back u (z i)).1-(I.path E back u (z j)).1‖^3) (Icc I.a I.b) := by
    simp only [div_eq_mul_inv]
    exact continuousOn_const.mul (hcontρ i j _ he 3)
  set G3 := fun i j : Fin N => ∫ u in I.a..I.b,charge N/max (E.ε N) ‖(I.path E back u (z i)).1-(I.path E back u (z j)).1‖^3 with hG3d
  have hN1 : 0≤powScale 1 N := Real.rpow_nonneg hn.le _
  -- one term
  have hterm (i : Fin N) (hi : i∈S₀) (j : Fin N) :
      |∫ t in I.a..I.b, Step.Hform N E χ (nearK E χ N) (stt_r E N) t (I.path E back t (z i)) (I.path E back t (z j))
        (stt_duh I back (stt_Fext E χ Z I back i j) t)|≤CH*powScale 1 N*(I.h*(T' i+D i)*G3 i j) := by
    obtain ⟨hFc,hw⟩ := stt_ext_w I E Z hE hZ ht' hh hd he hχ hf hfd Cs hCs hsec hcl back s hs i j hi
    have h := hHb i j _ (stt_duh_cont I ht' back _ hFc) (fun _ => I.h*(T' i+D i))
      continuousOn_const hw
    refine h.trans_eq ?_
    rw [intervalIntegral.integral_const_mul]
  have hnear (i j : Fin N) (hi : i∈S₀) (hj : j∈S₀) : I.h*G3 i j≤16*U i j := by
    have h1 := hdwell (z i) (z j) (hspeed i hi) (hspeed j hj)
    have hint : G3 i j≤(I.pr E back (z i) (z j))⁻¹*∫ u in I.a..I.b,charge N/(ratioRho I E back (z i) (z j) u)^2 := by
      rw [←intervalIntegral.integral_const_mul]
      have h2 : ContinuousOn (fun u => charge N/(ratioRho I E back (z i) (z j) u)^2) (Icc I.a I.b) := by
        unfold ratioRho
        simp only [div_eq_mul_inv]
        exact continuousOn_const.mul (hcontρ i j _ he 2)
      refine intervalIntegral.integral_mono_on ht'.order ((hq3 i j).intervalIntegrable_of_Icc ht'.order)
        ((continuousOn_const.mul h2).intervalIntegrable_of_Icc ht'.order) fun u hu => ?_
      unfold ratioRho
      set ρ := max (E.ε N) ‖(I.path E back u (z i)).1-(I.path E back u (z j)).1‖ with hρ
      have hρ0 : 0<ρ := he.trans_le (le_max_left _ _)
      have h3 := hrρ i j u hu
      rw [←hρ] at h3
      rw [inv_mul_eq_div,div_div]
      refine div_le_div_of_nonneg_left hq (mul_pos (pow_pos hρ0 2) (hr0 i j)) ?_
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    rw [intervalIntegral.integral_of_le ht'.order,←integral_Icc_eq_integral_Ioc] at hint
    have h3 := hint.trans (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (hr0 i j).le))
    refine (mul_le_mul_of_nonneg_left h3 hh.le).trans_eq ?_
    rw [hUd]
    ring
  have hfar (i j : Fin N) (hij : ¬P i j) : G3 i j≤I.h*B i j := by
    have h1 : I.h*B i j=∫ u in I.a..I.b,
        charge N*(max (dPlus I.h N) ‖(I.path E back u (z i)).1-(I.path E back u (z j)).1‖^3)⁻¹ := by
      rw [hBd]
      unfold Step.Bker
      rw [intervalIntegral.integral_const_mul,←mul_assoc,mul_div_cancel₀ _ hh.ne']
    rw [h1]
    refine intervalIntegral.integral_mono_on ht'.order ((hq3 i j).intervalIntegrable_of_Icc ht'.order)
      ((continuousOn_const.mul (hcontρ i j _ hRpos 3)).intervalIntegrable_of_Icc ht'.order) fun u hu => ?_
    have h2 : dPlus I.h N<I.pr E back (z i) (z j) := not_le.mp hij
    have h3 := h2.trans_le (hrρ i j u hu)
    have h4 : dPlus I.h N<‖(I.path E back u (z i)).1-(I.path E back u (z j)).1‖ := by
      rcases lt_max_iff.mp h3 with h|h
      · exact absurd heR (not_le.mpr h)
      · exact h
    rw [max_eq_right h4.le,max_eq_right (heR.trans h4.le),←div_eq_mul_inv]
  -- the sum
  set Pn := fun i : Fin N => ∑ j∈(S₀.erase i).filter (P i),U i j with hPn
  set Rf := fun i : Fin N => ∑ j∈S₀.erase i,B i j with hRf
  have h1 : ∀ i∈S'',∑ j∈S''.erase i,|∫ t in I.a..I.b, Step.Hform N E χ (nearK E χ N) (stt_r E N) t
        (I.path E back t (z i)) (I.path E back t (z j)) (stt_duh I back (stt_Fext E χ Z I back i j) t)|≤
      CH*powScale 1 N*(16*((T' i+D i)*Pn i)+I.h^2*((T' i+D i)*Rf i)) := by
    intro i hi
    have hiS := hS'S hi
    have hM0 : 0≤T' i+D i := add_nonneg (hT0 i hiS) (hD0 i)
    refine (sum_le_sum fun j _ => hterm i hiS j).trans ?_
    rw [←mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCH.le hN1)
    rw [←sum_filter_add_sum_filter_not (S''.erase i) (P i)]
    refine add_le_add ?_ ?_
    · have h2 : ∀ j∈(S''.erase i).filter (P i),I.h*(T' i+D i)*G3 i j≤(16*(T' i+D i))*U i j := by
        intro j hj
        have hjS := hS'S (mem_of_mem_erase (mem_filter.mp hj).1)
        have h := mul_le_mul_of_nonneg_left (hnear i j hiS hjS) hM0
        exact le_of_eq_of_le (by ring) (h.trans_eq (by ring))
      refine (sum_le_sum h2).trans ?_
      rw [←mul_sum,←mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) hM0)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (erase_subset_erase _ hS'S)) fun j _ _ => hU0 i j
    · have h2 : ∀ j∈(S''.erase i).filter (fun j => ¬P i j),I.h*(T' i+D i)*G3 i j≤(I.h^2*(T' i+D i))*B i j := by
        intro j hj
        have h := mul_le_mul_of_nonneg_left (hfar i j (mem_filter.mp hj).2) (mul_nonneg hh.le hM0)
        exact h.trans_eq (by ring)
      refine (sum_le_sum h2).trans ?_
      rw [←mul_sum,←mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sq_nonneg _) hM0)
      exact sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans (erase_subset_erase _ hS'S))
        fun j _ _ => (hBp _ _).1
  change |∑ i∈S'',∑ j∈S''.erase i,∫ t in I.a..I.b, Step.Hform N E χ (nearK E χ N) (stt_r E N) t
        (I.path E back t (z i)) (I.path E back t (z j)) (stt_duh I back (stt_Fext E χ Z I back i j) t)|≤_
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => abs_sum_le_sum_abs _ _).trans ?_)
  refine (sum_le_sum h1).trans_eq ?_
  rw [←mul_sum,sum_add_distrib,←mul_sum,←mul_sum]

set_option maxHeartbeats 400000 in
/-- **The near square sum** `∑_i (∑_j U_ij)² ≤ 3 L² Λ₁² h³ / ε²`. -/
theorem stt_ext_near_sq (I : Step N) (E : Env) (hab : I.a≤I.b) (hh : 0<I.h) (he : 0<E.ε N) (heh : E.ε N≤I.h) (hN2 : 2≤N)
    (back : Bool) (z : Config N) (S₀ : Finset (Fin N)) (Λ Λ1 : ℝ) (hP : I.Prices E back Λ S₀ z) (hΛ1 : Λ≤Λ1) (hΛ10 : 0≤Λ1) :
    ∑ i∈S₀,stt_extPn I E back S₀ z i^2≤Λ1*(I.h^2*(3*logScale N^2/E.ε N^2)*(Λ1*I.h)) := by
  classical
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hq : 0≤charge N := by unfold charge; positivity
  have hL : 1≤logScale N := eib_L_ge_one hN2
  unfold stt_extPn
  set L := logScale N with hLd
  set P := fun i j : Fin N => I.near E back (z i) (z j) with hPd
  set U := fun i j : Fin N => I.h*I.pb E back (z i) (z j)/I.pr E back (z i) (z j) with hUd
  have hΛΛ1 := hΛ1
  have hr (i j : Fin N) : E.ε N≤I.pr E back (z i) (z j) := stt_ext_pr_ge I E hab back _ _
  have hr0 (i j : Fin N) : 0<I.pr E back (z i) (z j) := he.trans_le (hr i j)
  have hu0 (i j : Fin N) : 0<I.pu E back (z i) (z j) :=
    lt_of_lt_of_le (div_pos (hr0 i j) hh) (le_max_right _ _)
  have hdeg (i : Fin N) (hi : i∈S₀) : (((S₀.erase i).filter (P i)).card:ℝ)≤Λ1 := (hP.degree i hi).trans hΛΛ1
  have hU2 : ∑ i∈S₀,∑ j∈(S₀.erase i).filter (P i),U i j^2≤I.h^2*(3*L^2/E.ε N^2)*(Λ1*I.h) := by
    have h1 : ∀ i∈S₀,∀ j∈(S₀.erase i).filter (P i),U i j^2≤
        I.h^2*(3*L^2/E.ε N^2)*(I.pb E back (z i) (z j)^2/I.pu E back (z i) (z j)) := by
      intro i hi j hj
      have hjS := mem_of_mem_erase (mem_filter.mp hj).1
      set ρ := I.pr E back (z i) (z j) with hρ
      set u := I.pu E back (z i) (z j) with hu
      set b := I.pb E back (z i) (z j) with hb
      have hρ0 : 0<ρ := hr0 i j
      have huu : 0<u := hu0 i j
      have hu3 : u≤3*L^2/E.ε N^2*ρ^2 := by
        have h2 : (1:ℝ)≤L^2 := one_le_pow₀ hL
        have h3 : (1:ℝ)≤ρ^2/E.ε N^2 := by
          rw [le_div_iff₀ (by positivity),one_mul]
          exact pow_le_pow_left₀ he.le (hr i j) 2
        have e : 3*L^2/E.ε N^2*ρ^2=3*L^2*(ρ^2/E.ε N^2) := by ring
        rw [e,hu]
        refine max_le ?_ ?_
        · have h4 := (norm_sub_le (z i).2 (z j).2).trans (add_le_add (hP.speed i hi) (hP.speed j hjS))
          rw [←hLd] at h4
          refine h4.trans ((?_ : L^2+L^2≤3*L^2*1).trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
          linarith
        · have h4 : ρ/I.h≤ρ^2/E.ε N^2 := by
            rw [div_le_div_iff₀ hh (by positivity)]
            have h5 : E.ε N*E.ε N≤ρ*I.h := mul_le_mul (hr i j) heh he.le hρ0.le
            exact le_of_le_of_eq (mul_le_mul_of_nonneg_left (le_of_eq_of_le (pow_two _) h5) hρ0.le) (by ring)
          rw [←hρ]
          exact h4.trans (le_mul_of_one_le_left (by positivity) (by linarith))
      have e : U i j^2=I.h^2*(b^2/u)*(u/ρ^2) := by
        rw [hUd]
        dsimp only
        rw [←hρ,←hb]
        field_simp
      rw [e]
      have h6 : u/ρ^2≤3*L^2/E.ε N^2 := (div_le_iff₀ (by positivity)).2 hu3
      refine (mul_le_mul_of_nonneg_left h6 (mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) huu.le))).trans_eq ?_
      ring
    refine (sum_le_sum fun i hi => sum_le_sum (h1 i hi)).trans ?_
    simp_rw [←mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact hP.sum₁.trans (mul_le_mul_of_nonneg_right hΛΛ1 hh.le)
  change ∑ i∈S₀,(∑ j∈(S₀.erase i).filter (P i),U i j)^2≤Λ1*(I.h^2*(3*L^2/E.ε N^2)*(Λ1*I.h))
  have hP2 : ∑ i∈S₀,(∑ j∈(S₀.erase i).filter (P i),U i j)^2≤Λ1*(I.h^2*(3*L^2/E.ε N^2)*(Λ1*I.h)) := by
    have h1 : ∀ i∈S₀,(∑ j∈(S₀.erase i).filter (P i),U i j)^2≤Λ1*∑ j∈(S₀.erase i).filter (P i),U i j^2 := fun i hi =>
      (sq_sum_le_card_mul_sum_sq (s:=(S₀.erase i).filter (P i)) (f:=U i)).trans
        (mul_le_mul_of_nonneg_right (hdeg i hi) (sum_nonneg fun _ _ => sq_nonneg _))
    refine (sum_le_sum h1).trans ?_
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left hU2 hΛ10
  have hL0 : 0≤L := by linarith
  exact hP2

end ChaosF.Proofs
