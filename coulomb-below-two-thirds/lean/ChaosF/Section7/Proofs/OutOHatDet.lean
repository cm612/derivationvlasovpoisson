module

public import ChaosF.Section7.Proofs.OutOHatDetInputs
public import ChaosF.Section7.Proofs.OutOMatDetRows
public import ChaosF.Section7.Proofs.OutOMatDetPoint
public import ChaosF.Section7.Proofs.PdoA

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical

set_option maxHeartbeats 650000 in
/-- Deterministic matrix reduction for the translated visit weights. -/
theorem out_o_hat_det {N : ℕ} (F : Pred) (L : Restart N) (Z : Config N) (y : Fin N → Fin N → ℝ → Pos)
    (κ z Λ Λ₀ K A : ℝ) (hK : 1 ≤ K) (hΛ : 0 ≤ Λ) (hΛK : Λ ≤ K) (hΛ₀K : Λ₀ ≤ K)
    (hh : 0 ≤ L.I.h) (hab : L.I.a ≤ L.I.b) (hrr : 0 ≤ rr L) (hr : rr L ≤ dPlus L.I.h N)
    (hZ₀ : 0 < scZ0 N) (hH : L.I.h^2 ≤ powScale (-10000) N)
    (S₀ S : Finset (Fin N)) (hS : S ⊆ S₀) (hlist : RList F L false Z Λ S₀)
    (hp : L.I.Prices F.E false Λ₀ S₀ Z) (sl : Fin N → ℝ) (hs : DevBound F L false Z Λ S₀ sl)
    (hcap : ∀ i ∈ S₀, sl i ≤ K * Real.sqrt (L.I.h/likelihoodScale N))
    (hB : ∀ i j, 0 ≤ L.I.Bker F.E false (rr L) (Z i) (Z j))
    (hBM : ∀ i j, i ∈ S₀ → j ∈ S₀ → i ≠ j →
      L.I.h^2 * L.I.Bker F.E false (rr L) (Z i) (Z j) ≤ 16*powScale (-10000) N)
    (hrow : ∀ i ∈ S₀, L.I.h^2 * (∑ l ∈ S₀.erase i, L.I.Bker F.E false (rr L) (Z i) (Z l)) ≤
      (8*L.I.h/scRf N)*Drow F L false Z i)
    (hG : ∀ i j, L.I.h^2 * L.I.Bker F.E false (rr L) (Z i) (Z j) ≤
      (8*L.I.h/rr L)*out_o_G F L false (Z i) (Z j))
    (hTmono : ∀ i k, Tw F L false Z (Icc L.I.b L.T') i k ≤ Tw F L false Z (Icc F.α F.θ) i k)
    (hd : OutOHatInputs F L Z y κ z A S₀ S) :
    let h := L.I.h
    let γ := powScale (-10000) N
    let C := h*(h+a0 L.I.d N)+K*(charge N/scZ0 N)
    let U := Real.sqrt (h/likelihoodScale N)
    let τ := scTau N
    τ * (∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => scRdir N ≤ L.I.pr F.E false (Z i) (Z j)),
      Ww F L false Z y κ z (Icc L.I.b L.T') i j *
        ∑ k ∈ (S.erase i).erase j, Tw F L false Z (Icc L.I.b L.T') i k *
          (matT F L false Z (rr L) S₀ sl i + matT F L false Z (rr L) S₀ sl k)) ≤
    K * (2*(h^2*C)*(τ*(A*(N*τ^3))) + (16*h/scRf N*C)*(τ*(A*out_o_budget L)) +
      (h^2+16*γ*K+32*γ)*tiny L eta + (32*h/rr L*U)*(τ*(A*τ^2)) +
      (32*γ)*(τ*(A*(N*τ^3*h*rr L))) + 2*h^2*(τ*(A*out_o_mat_five_cost F L))) := by
  intro h γ C U τ
  let M := 16 * γ
  let B := fun i j => L.I.Bker F.E false (rr L) (Z i) (Z j)
  let P := fun i j => if i = j then 0 else out_o_mat_near F L false (Z i) (Z j)
  let Near := out_o_near_term F L false Z S₀ 1
  let D := fun i => Drow F L false Z i
  let G := fun i j => out_o_G F L false (Z i) (Z j)
  let Rep := out_o_Grep F L false Z
  let X := fun i j k => ((S₀.erase i).erase j).erase k
  let Four := fun i j k => ∑ l ∈ X i j k, out_o_mat_near F L false (Z j) (Z l)
  let Five := fun flag i j k => ∑ l ∈ X i j k, ∑ n ∈ (X i j k).erase l,
    B (if flag = true then k else i) l * out_o_mat_near F L false (Z l) (Z n)
  let W := fun i j => Ww F L false Z y κ z (Icc L.I.b L.T') i j
  let Wf := fun i j => if scRdir N ≤ L.I.pr F.E false (Z i) (Z j) then W i j else 0
  let T := Tw F L false Z (Icc L.I.b L.T')
  let Tf := Tw F L false Z (Icc F.α F.θ)
  let Q := fun i (_j : Fin N) k => matT F L false Z (rr L) S₀ sl i + matT F L false Z (rr L) S₀ sl k
  have hK0 := zero_le_one.trans hK
  have hτ : 0 ≤ τ := by unfold τ scTau powScale; positivity
  have hγ : 0 ≤ γ := by unfold γ powScale; positivity
  have hM : 0 ≤ M := by positivity
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hbase : 0 ≤ h*(h+a0 L.I.d N) := by
    have hA0 : 0 ≤ a0 L.I.d N := by unfold a0 scD likelihoodScale charge; positivity
    exact mul_nonneg hh (add_nonneg hh hA0)
  have hC : 0 ≤ C := add_nonneg hbase (mul_nonneg hK0 (div_nonneg hq hZ₀.le))
  have hU : 0 ≤ U := Real.sqrt_nonneg _
  have hP (i j) : 0 ≤ P i j := by unfold P; split; exact le_rfl; exact out_o_mat_near_nonneg ..
  have hPs (i j) : P i j = P j i := by
    by_cases e : i=j
    · subst j; rfl
    · have er : j ≠ i := Ne.symm e
      simp only [P, e, er, ite_false]
      exact out_o_mat_price_symm F L false (Z i) (Z j)
  have hPdiag (i) : P i i = 0 := if_pos rfl
  have hG0 (i j) : 0 ≤ G i j := by
    unfold G out_o_G
    exact mul_nonneg hq (intervalIntegral.integral_nonneg hab fun _ _ => by positivity)
  have hGs (i j) : G i j = G j i := by
    unfold G out_o_G
    simp only [Prod.fst_sub, norm_sub_rev ((F.E.φ _ (L.I.from' false) (Z i)).1)]
  have hGrep0 (i j k) : 0 ≤ Rep i j k :=
    add_nonneg (hG0 i j) (mul_nonneg (by norm_num) (add_nonneg (hG0 i k) (hG0 j k)))
  have hD0 (i) : 0 ≤ D i := by
    unfold D Drow
    exact mul_nonneg (mul_nonneg (by unfold scRf powScale; positivity) hq)
      (Finset.sum_nonneg fun _ _ => intervalIntegral.integral_nonneg hab fun _ _ =>
        inv_nonneg.mpr (pow_nonneg (add_nonneg hrr (norm_nonneg _)) _))
  have hW (i j) : 0 ≤ W i j := by unfold W Ww; split <;> positivity
  have hWf (i j) : 0 ≤ Wf i j := by unfold Wf; split; exact hW _ _; exact le_rfl
  have hWle (i j) : Wf i j ≤ W i j := by unfold Wf; split; exact le_rfl; exact hW _ _
  have hT (i k) : 0 ≤ T i k := pdo_Tw_nonneg ..
  have hs' (i) (hi : i ∈ S₀) : sl i ≤ K*(C + ∑ l ∈ S₀.erase i, P i l) :=
    out_o_mat_det_dev F L false Z Λ Λ₀ K hΛ hΛK hΛ₀K hq hZ₀ hbase S₀ hlist hp sl hs i hi
  have hcapped (i) (hi : i ∈ S₀) : ∑ l ∈ S₀.erase i, h^2*B i l ≤ M*K := by
    have hcap' : ∑ l ∈ S₀.erase i, min 1 (B i l) ≤ K := by
      refine (Finset.sum_le_sum fun l (_ : l ∈ S₀.erase i) => ?_).trans ((hlist.capped i hi).trans hΛK)
      exact le_add_of_nonneg_right (le_min zero_le_one (hB l i))
    calc
      _ ≤ ∑ l ∈ S₀.erase i, M * min 1 (B i l) := by
        apply Finset.sum_le_sum
        intro l hl
        obtain ⟨hne, hl₀⟩ := Finset.mem_erase.mp hl
        by_cases hle : B i l ≤ 1
        · rw [min_eq_right hle]
          exact mul_le_mul_of_nonneg_right (hH.trans (by dsimp [M]; linarith)) (hB _ _)
        · rw [min_eq_left (le_of_not_ge hle), mul_one]
          exact hBM i l hi hl₀ hne.symm
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hcap' hM
  have hOld (i j k m) (hij : i≠j) (hik : i≠k) (hjk : j≠k) (hm : m=i ∨ m=k) :
      (∑ l ∈ ({i,j,k} : Finset (Fin N)).erase m, h^2*B m l) ≤ (8*h/rr L)*Rep i j k := by
    rcases hm with hm | hm <;> subst m
    · have he : ({i,j,k} : Finset (Fin N)).erase i = {j,k} := by
        ext l
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, he | he | he⟩
          exacts [False.elim (hne he), Or.inl he, Or.inr he]
        · rintro (rfl | rfl)
          exacts [⟨hij.symm, Or.inr (Or.inl rfl)⟩, ⟨hik.symm, Or.inr (Or.inr rfl)⟩]
      rw [he, Finset.sum_insert (by simpa using hjk), Finset.sum_singleton]
      refine (add_le_add (hG i j) (hG i k)).trans ?_
      change _ ≤ (8*h/rr L)*(G i j + 2*(G i k + G j k))
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [hG0 i k, hG0 j k]
    · have he : ({i,j,k} : Finset (Fin N)).erase k = {i,j} := by
        ext l
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, he | he | he⟩
          exacts [Or.inl he, Or.inr he, False.elim (hne he)]
        · rintro (rfl | rfl)
          exacts [⟨hik, Or.inl rfl⟩, ⟨hjk, Or.inr (Or.inl rfl)⟩]
      rw [he, Finset.sum_insert (by simpa using hij), Finset.sum_singleton]
      refine (add_le_add (hG k i) (hG k j)).trans ?_
      change _ ≤ (8*h/rr L)*(G i j + 2*(G i k + G j k))
      change (8*h/rr L)*G k i + (8*h/rr L)*G k j ≤ _
      rw [← mul_add, hGs k i, hGs k j]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [hG0 i j, hG0 i k, hG0 j k]
  let V := fun i (_j : Fin N) k => D i + D k
  let Lhs := fun i j k => 2*(h^2*C)*1 + (16*h/scRf N*C)*V i j k + (h^2+M*K+2*M)*Near i j k +
    (32*h/rr L*U)*Rep i j k + (2*M)*Four i j k + h^2*Five false i j k + h^2*Five true i j k
  have hPoint (i j k) (hi : i ∈ S₀) (hj : j ∈ S₀) (hk : k ∈ S₀)
      (hij : i≠j) (hik : i≠k) (hjk : j≠k) : Q i j k ≤ K*Lhs i j k := by
    have key (m) (hm : m=i ∨ m=k) : ∑ l ∈ X i j k, P m l ≤ ∑ l ∈ S₀.erase m, P m l :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => by
        simp only [X, Finset.mem_erase] at hl ⊢
        exact ⟨hm.elim (fun e => e.symm ▸ hl.2.2.1) (fun e => e.symm ▸ hl.1), hl.2.2.2⟩)
        (fun l _ _ => hP m l)
    have hbound : (∑ l ∈ X i j k, (P i l + P j l + P k l)) ≤ Near i j k + Four i j k := by
      have hj' : ∀ l ∈ X i j k, P j l = out_o_mat_near F L false (Z j) (Z l) := by
        intro l hl
        simp only [X, Finset.mem_erase] at hl
        exact if_neg hl.2.1.symm
      unfold Near out_o_near_term Four
      rw [← out_o_mat_det_near_row F L false Z S₀ hr i hi, ← out_o_mat_det_near_row F L false Z S₀ hr k hk]
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl hj']
      linarith only [key i (Or.inl rfl), key k (Or.inr rfl)]
    have hEndpoint (flag : Bool) :
        matT F L false Z (rr L) S₀ sl (if flag then k else i) ≤ K *
          (h^2*C + 2*C*((8*h/scRf N)*D (if flag then k else i)) +
           (h^2+M*K)*(∑ l ∈ S₀.erase (if flag then k else i), P (if flag then k else i) l) +
           2*U*((8*h/rr L)*Rep i j k) + M*(Near i j k+Four i j k) + h^2*Five flag i j k) := by
      let m := if flag then k else i
      have hm : m=i ∨ m=k := by cases flag <;> simp [m]
      have hmS : m ∈ S₀ := hm.elim (fun e => e.symm ▸ hi) (fun e => e.symm ▸ hk)
      have hb := out_o_mat_det_point S₀ (fun x y => h^2*B x y) P sl K C U (h^2) M
        ((8*h/scRf N)*D m) ((8*h/rr L)*Rep i j k) hK0 hC hU (sq_nonneg _) hM
        (fun x y => mul_nonneg (sq_nonneg _) (hB x y)) hBM hP hPs hPdiag i j k m hi hj hk hij hik hjk hm hs' hcap
        (by rw [← Finset.mul_sum]; exact hrow m hmS) (hcapped m hmS) (hOld i j k m hij hik hjk hm)
      dsimp only at hb
      have hFive : (∑ l ∈ X i j k, ∑ n ∈ (X i j k).erase l, h^2*B m l*P l n) = h^2*Five flag i j k := by
        unfold Five
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        apply Finset.sum_congr rfl
        intro n hn
        rw [show P l n = out_o_mat_near F L false (Z l) (Z n) from if_neg (Finset.mem_erase.mp hn).1.symm]
        ring
      have eq : matT F L false Z (rr L) S₀ sl m = h^2*sl m + ∑ l ∈ S₀.erase m, (h^2*B m l)*(sl m+sl l) := by
        unfold matT B h
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      rw [eq]
      change _ ≤ _ at hb
      refine hb.trans (mul_le_mul_of_nonneg_left ?_ hK0)
      rw [hFive]
      have ht := mul_le_mul_of_nonneg_left hbound hM
      linarith only [ht]
    have h₁ := hEndpoint false
    have h₂ := hEndpoint true
    simp only [Bool.false_eq_true, if_false] at h₁
    simp only [if_true] at h₂
    have eNear : (∑ l ∈ S₀.erase i, P i l) + (∑ l ∈ S₀.erase k, P k l) = Near i j k := by
      unfold Near out_o_near_term
      rw [← out_o_mat_det_near_row F L false Z S₀ hr i hi, ← out_o_mat_det_near_row F L false Z S₀ hr k hk]
    change matT F L false Z (rr L) S₀ sl i + matT F L false Z (rr L) S₀ sl k ≤ _
    refine (add_le_add h₁ h₂).trans_eq ?_
    unfold Lhs V
    rw [← eNear]
    ring
  have hMono (H : Fin N → Fin N → Fin N → ℝ) (hH₀ : ∀ i j k, 0 ≤ H i j k)
      (t : Fin N → Fin N → ℝ) (ht : ∀ i k, T i k ≤ t i k) :
      matrixTripleSum S Wf T H ≤ matrixTripleSum S W t H := by
    unfold matrixTripleSum
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (mul_le_mul (hWle i j) (ht i k) (hT i k) (hW i j)) (hH₀ i j k)
  have hFilter (H : Fin N → Fin N → Fin N → ℝ) :
      matrixTripleSum S Wf T H =
        ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => scRdir N ≤ L.I.pr F.E false (Z i) (Z j)),
          W i j * ∑ k ∈ (S.erase i).erase j, T i k * H i j k := by
    rw [matrix_triple_sum_nested]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    unfold Wf
    split <;> simp_all
  have h₁ : τ * matrixTripleSum S Wf T (fun _ _ _ => 1) ≤ τ*(A*(N*τ^3)) := by
    apply mul_le_mul_of_nonneg_left _ hτ
    refine (hMono _ (fun _ _ _ => zero_le_one) T (fun _ _ => le_rfl)).trans ?_
    simpa only [matrix_triple_sum_nested, mul_one] using hd.unit
  have hd' : τ * matrixTripleSum S Wf T V ≤ τ*(A*out_o_budget L) := by
    apply mul_le_mul_of_nonneg_left _ hτ
    refine (hMono V (fun i _ k => add_nonneg (hD0 i) (hD0 k)) T (fun _ _ => le_rfl)).trans ?_
    rw [matrix_triple_sum_nested]
    exact hd.drow
  have hn' : τ * matrixTripleSum S Wf T Near ≤ tiny L eta := by rw [hFilter]; exact hd.near
  have hg' : τ * matrixTripleSum S Wf T Rep ≤ τ*(A*τ^2) := by
    apply mul_le_mul_of_nonneg_left _ hτ
    refine (hMono Rep hGrep0 T (fun _ _ => le_rfl)).trans ?_
    rw [matrix_triple_sum_nested]
    exact hd.rep
  have hfour : τ * matrixTripleSum S Wf T Four ≤ τ*(A*(N*τ^3*h*rr L)) := by
    apply mul_le_mul_of_nonneg_left _ hτ
    refine (hMono Four (fun _ _ _ => Finset.sum_nonneg fun _ _ => out_o_mat_near_nonneg ..) Tf hTmono).trans hd.four
  have hfive (flag : Bool) : τ * matrixTripleSum S Wf T (Five flag) ≤ τ*(A*out_o_mat_five_cost F L) := by
    apply mul_le_mul_of_nonneg_left _ hτ
    refine (hMono (Five flag) (fun _ _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => mul_nonneg (hB _ _) (out_o_mat_near_nonneg ..)) Tf hTmono).trans ?_
    exact hd.five flag
  have hsum := matrix_triple_sum_mono S Wf T hWf hT Q (fun i j k => K*Lhs i j k) (by
    intro i hi j hj k hk
    obtain ⟨hji, hjS⟩ := Finset.mem_erase.mp hj
    obtain ⟨hkj, hk'⟩ := Finset.mem_erase.mp hk
    obtain ⟨hki, hkS⟩ := Finset.mem_erase.mp hk'
    exact hPoint i j k (hS hi) (hS hjS) (hS hkS) hji.symm hki.symm hkj.symm)
  rw [matrix_triple_sum_scale] at hsum
  have hsum' := mul_le_mul_of_nonneg_left hsum hτ
  rw [show τ*(K*matrixTripleSum S Wf T Lhs)=K*(τ*matrixTripleSum S Wf T Lhs) by ring] at hsum'
  change τ * (∑ i ∈ S, ∑ j ∈ (S.erase i).filter _, W i j *
    ∑ k ∈ (S.erase i).erase j, T i k * Q i j k) ≤ _
  rw [← hFilter Q]
  refine hsum'.trans (mul_le_mul_of_nonneg_left ?_ hK0)
  unfold Lhs
  simp only [matrix_triple_sum_add, matrix_triple_sum_scale]
  have h1 := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*(h^2*C) by positivity)
  have h2 := mul_le_mul_of_nonneg_left hd' (show 0 ≤ 16*h/scRf N*C by
    exact mul_nonneg (div_nonneg (by positivity) (by unfold scRf powScale; positivity)) hC)
  have h3 := mul_le_mul_of_nonneg_left hn' (show 0 ≤ h^2+M*K+2*M by positivity)
  have h4 := mul_le_mul_of_nonneg_left hg' (show 0 ≤ 32*h/rr L*U by positivity)
  have h5 := mul_le_mul_of_nonneg_left hfour (show 0 ≤ 2*M by positivity)
  have h6 := mul_le_mul_of_nonneg_left (hfive false) (sq_nonneg h)
  have h7 := mul_le_mul_of_nonneg_left (hfive true) (sq_nonneg h)
  unfold M at h3 h5 ⊢
  nlinarith only [h1, h2, h3, h4, h5, h6, h7]

end ChaosF.Proofs
