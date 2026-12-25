module

public import ChaosF.Section7.Proofs.OutODIndex
public import ChaosF.Section7.Proofs.ArrRepeatPoint
public import ChaosF.Section7.Proofs.ArrLightDegree
public import ChaosF.Section7.Proofs.OutOLinear

/-! # Bounding the regularised direct price, including the smallest radii -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical

theorem out_o_radius {N : ℕ} {F : Pred} {L : Restart N} {b : Bool}
    {pad Cf cf κ A : ℝ} {Z : Config N} {S : Finset (Fin N)}
    (hw : arr_WindowSetup F (L.I.from' b) N pad Cf cf)
    (ho : ∃ M, L.Ok F M) (hO : L.Outer) (hd : arr_TubeData F L b Z κ A S)
    (i : Fin N) (hi : i ∈ S) (j : Fin N) (hj : j ∈ S) :
    out_o_rad F L b Z i j ∈ Icc (scRdir N) ((N:ℝ)^6) := by
  have hn : 2 ≤ N := by have := hw.pop; omega
  have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn₀ := zero_lt_one.trans_le hn₁
  have hreq : rr L = (N : ℝ) ^ (-(0.4989675 : ℝ)) := by
    rw [rr, hO.1]
    unfold dPlus sch1 scLam powScale
    conv_lhs => arg 1; arg 1; arg 1; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hn₀, ← Real.rpow_mul hn₀.le, ← Real.rpow_sub hn₀]
    congr 1
    norm_num [eta]
  obtain ⟨_,hok⟩ := ho
  have ht : L.I.InTime F.E.T :=
    ⟨hw.start.trans hok.start,hok.order,hok.suffix.trans (hok.stop.trans hw.stop),hok.len⟩
  have hN : 1 ≤ (N:ℝ)^6 := one_le_pow₀ hn₁
  unfold out_o_rad
  rw [hreq]
  refine ⟨le_trans ?_ (le_max_left _ _),max_le ?_ ?_⟩
  · unfold scRdir scRf powScale
    rw [← Real.rpow_add hn₀]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [eta])
  · exact (Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num)).trans hN
  have hpr := (ratio_price_min L.I F.E hw.env ht hn b (Z i) (Z j)).2.2.1 L.I.a
    (left_mem_Icc.mpr ht.order)
  apply hpr.trans
  exact max_le ((Real.rpow_le_one_of_one_le_of_nonpos hn₁
    (show -F.E.β ≤ 0 by linarith [hw.env.beta.1])).trans hN)
    (arr_rep_box hw hd i j hi hj _ ⟨hok.start,hok.order.trans (hok.suffix.trans hok.stop)⟩)

variable {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N)
    (S : Finset (Fin N)) (κ z A : ℝ)

theorem out_o_dheavy (B C M : ℝ) (hz : z ∈ Icc (F.E.ε N) (scRho N))
    (ht : 0 < scTau N) (hd : arr_TubeData F L b Z κ A S)
    (hB : ∀ i ∈ S, ∑ k ∈ S.erase i, min 1 (Tw F L b Z (Icc F.α F.θ) i k / scTau N^2) ≤ B)
    (hr : ∀ i ∈ S, ∀ j ∈ S, out_o_rad F L b Z i j ∈ Icc (scRdir N) ((N:ℝ)^6))
    (hc : out_o_DB F L b Z κ C S (n:=1)
      (fun w => min 1 (coarseB F N (L.I.from' b) (w 0) (w 2))) M) :
    (∑ i ∈ S, ∑ j ∈ S.erase i,
      Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j * out_o_direct F L b Z i j *
        ∑ k ∈ ((S.erase i).erase j).filter
          (fun k => scTau N^2 ≤ Tw F L b Z (Icc F.α F.θ) i k), Tw F L b Z (Icc F.α F.θ) i k) ≤
      C*M*((3*(⌈A⌉₊+⌈B⌉₊)^2:ℕ):ℝ) := by
  let X := Tw F L b Z (Icc F.α F.θ)
  let H (i k : Fin N) := scTau N^2 ≤ X i k
  obtain ⟨U,hU,heq⟩ := out_o_dindex S
    (Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T')) H (charge N/z^2)
      (out_o_direct F L b Z) X
  apply le_trans (le_of_eq heq)
  have hdeg : ∀ v, (U.filter fun e => ∃ i, e i = v).card ≤ 3*(⌈A⌉₊+⌈B⌉₊)^2 := by
    apply arr_light_degree F L b Z S κ A B z hz ht hd hB U
    intro e he
    obtain ⟨hinj, hm, hf, hx⟩ := hU e he
    exact ⟨hm, hf, fun h => (by decide : (0:Fin 3) ≠ 2) (hinj h), hx⟩
  apply hc z hz U ?_ _ hdeg
  intro e he
  obtain ⟨hinj, hm, hf, hx⟩ := hU e he
  exact ⟨hinj, hm, hf, hr _ (hm 0) _ (hm 1), ⟨hx, min_le_left _ _⟩⟩

open Finset

theorem out_o_dlight {N : ℕ} {P : Prof} {Bs : ℕ → ℝ} {T pad Cf cf : ℝ}
    (F : Pred) (L : Restart N) (b : Bool) (Z : Config N) (S : Finset (Fin N))
    (κ z A C : ℝ) (hz : z ∈ Icc (F.E.ε N) (scRho N)) (ht : scTau N ≤ 1)
    (hd : arr_TubeData F L b Z κ A S) (h : F.Setup (L.I.from' b) P Bs T pad Cf cf N)
    (ho : ∃ B, L.Ok F B) (hκ : 0 ≤ κ) (hρ : κ*scRho N ≤ scRf N)
    (hr : ∀ i ∈ S, ∀ j ∈ S, out_o_rad F L b Z i j ∈ Icc (scRdir N) ((N:ℝ)^6))
    (hc : out_o_DB F L b Z κ C S (n := 0) (fun _ => 1) 1) :
    (∑ i ∈ S, ∑ j ∈ S.erase i,
      Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j * out_o_direct F L b Z i j) ≤
        C * ((2 * ⌈A⌉₊ : ℕ) : ℝ) := by
  obtain ⟨U,hmember,heq⟩ := arr_ext_index S
    (Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T')) (charge N/z^2)
    (fun e => out_o_direct F L b Z (e 0) (e 1))
  apply le_trans (le_of_eq heq)
  obtain ⟨S', hsub, hco⟩ := hd.coarse
  obtain ⟨B, hB⟩ := ho
  have hco' : F.Coarse (L.I.from' b) Z 20 (A * logScale N ^ (0 : ℕ)) S' := by simpa using hco
  have hdeg (v : Fin N) : (U.filter fun e => ∃ i, e i = v).card ≤ 2 * ⌈A⌉₊ := by
    have he (e : Fin 2 → Fin N) (he : e ∈ U) :
        e 0 ∈ S ∧ e 1 ∈ S ∧ Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') (e 0) (e 1) :=
      ⟨(hmember e he).2.1 0, (hmember e he).2.1 1, (hmember e he).2.2⟩
    simpa only [pow_zero, mul_one] using
      stg_pair_degree F L b Z P Bs T pad Cf cf κ z B A 0 h hB hκ hρ hz.2 S S' hsub hco' U he v
  have hτ₀ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hOne : (1 : ℝ) ∈ Icc (scTau N^2) 1 := ⟨pow_le_one₀ hτ₀ ht, le_rfl⟩
  have hprices := hc z hz U
    (fun e he => ⟨(hmember e he).1, (hmember e he).2.1, (hmember e he).2.2, hr _ ((hmember e he).2.1 0) _ ((hmember e he).2.1 1), hOne⟩)
    (2 * ⌈A⌉₊) hdeg
  simpa only [mul_one] using hprices

end ChaosF.Proofs
