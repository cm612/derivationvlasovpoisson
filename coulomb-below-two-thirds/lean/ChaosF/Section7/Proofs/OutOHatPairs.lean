module

public import ChaosF.Section7.Proofs.ArrExtPairs
public import ChaosF.Section7.Proofs.ArrHatPartner
public import ChaosF.Section7.Proofs.ArrHatAdjProof
public import ChaosF.Section7.Proofs.OutOHatFixed
public import ChaosF.Section7.Proofs.OutOHatJoin

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical

/-- Degree and speed controls for the translated fine visits. -/
structure OutOHatData {N : ℕ} (F : Pred) (L : Restart N) (Z : Config N)
    (y : Fin N → Fin N → ℝ → Pos) (κ A : ℝ) (S : Finset (Fin N)) : Prop where
  coarse : ∃ S' : Finset (Fin N), S ⊆ S' ∧ F.Coarse L.I.a Z 20 A S'
  spd : ∀ i ∈ S, ∀ j ∈ S, S7.spd F L false Z i j ≤ 4*logScale N^2
  adj : ∀ z ≤ scRho N, ∀ i ∈ S, ∀ j ∈ S, Fine F L false Z y κ z (Icc L.I.b L.T') i j →
    j ∈ F.ccomp L.I.a Z 20 i ∧ i ∈ F.ccomp L.I.a Z 20 j

theorem out_o_hat_data (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    arr_hat_On P Bs T pad Cf cf a χ fun F L Z y _ A _ _ S => OutOHatData F L Z y κ A S := by
  have ht := out_o_hat_lift (χ:=χ) hP
    (arr_tube_data P hP Bs T pad Cf cf κ (2*(a+1)) hκ (by linarith))
  let Adj : arr_hat_Query := fun {N} F L Z y _ _ _ _ S =>
    ∀ z ≤ scRho N, ∀ i ∈ S, ∀ j ∈ S, Fine F L false Z y κ z (Icc L.I.b L.T') i j →
      j ∈ F.ccomp L.I.a Z 20 i ∧ i ∈ F.ccomp L.I.a Z 20 j
  have had : arr_hat_On P Bs T pad Cf cf (a+1) χ Adj := by
    obtain ⟨C,hC,m,n,hgood⟩ := arr_hat_adj P hP Bs T pad Cf cf κ χ hχ hκ (a+1) (by linarith)
    intro Cl ml Ct mt
    refine ⟨C,1,hC,one_pos,m,n,?_⟩
    intro F N L hn hs ho
    refine arr_hat_mono (hgood F N L hn hs ⟨_,ho⟩) ?_
    intro Zh ξ hZ
    obtain ⟨O,hO,hAdj⟩ := hZ
    intro Z S₀ _ _
    refine ⟨O,hO,?_⟩
    intro S hS z hz i hi j hj hf
    exact hAdj z hz i (Finset.mem_sdiff.mp (hS hi)).2 j (Finset.mem_sdiff.mp (hS hj)).2 hf
  refine out_o_hat_join ht had ?_
  intro N hn F L Z y Λ A B C c d S₀ S hS hh hd hh' hl hc hd' hA hB hAC hBC ht hAdj
  obtain ⟨S',hSS',hco⟩ := ht.coarse
  exact ⟨⟨S',hSS',arr_coarse_mono hAC hco⟩,ht.spd,hAdj⟩

theorem out_o_hat_pairs_gen {N : ℕ} {P : Prof} {Bs : ℕ → ℝ} {T pad Cf cf : ℝ}
    (F : Pred) (L : Restart N) (Z : Config N) (y : Fin N → Fin N → ℝ → Pos) (S : Finset (Fin N))
    (κ z A C X : ℝ) (hz : z ∈ Icc (F.E.ε N) (scRho N))
    (hd : OutOHatData F L Z y κ A S) (h : F.Setup (L.I.from' false) P Bs T pad Cf cf N)
    (_ho : ∃ B, L.Ok F B) (_hκ : 0 ≤ κ) (_hρ : κ*scRho N ≤ scRf N)
    (hA : 0 < A) (hC : 0 < C) (hX : 0 < X) (s : ℝ) (hs : charge N ≤ s)
    (J O : Finset (Fin N)) (g : (Fin 2 → Phase) → ℝ)
    (hc : out_o_hat_Test F L false Z y J O κ C g ((N:ℝ)^2*(X*(scTau N^3*scRf N^2*s))))
    (hg : ∀ w, g w ≤ (N:ℝ)^6) (V : Finset (Fin N)) (hv : V ⊆ S)
    (hav : ∀ i ∈ V, i ∉ O ∧ i ∉ J) :
    (∑ i ∈ V, ∑ j ∈ V.erase i,
      Ww F L false Z y κ z (Icc L.I.b L.T') i j *
        g (fun d => Z (![i,j] d))) ≤
      (1+C*X*(2*(A+1))) * (N*scTau N^3*s) := by
  obtain ⟨U,hm,heq⟩ := arr_ext_index V (Fine F L false Z y κ z (Icc L.I.b L.T'))
    (charge N/z^2) (fun e => g fun d => Z (e d))
  obtain ⟨S',hsub,hco⟩ := hd.coarse
  have hco' : F.Coarse L.I.a Z 20 (A * logScale N ^ (0 : ℕ)) S' := by simpa using hco
  have hdeg (v : Fin N) : (U.filter fun e => ∃ i, e i = v).card ≤ 2 * ⌈A⌉₊ := by
    have he (e : Fin 2 → Fin N) (he : e ∈ U) :
        e 0 ∈ V ∧ e 1 ∈ V ∧ Fine F L false Z y κ z (Icc L.I.b L.T') (e 0) (e 1) :=
      ⟨(hm e he).2.1 0,(hm e he).2.1 1,(hm e he).2.2⟩
    simpa only [pow_zero,mul_one] using
      arr_hat_partner_degree F L Z A 0 V S' (hv.trans hsub) hco' U
        (fun e he' => ⟨(he e he').1, (he e he').2.1⟩)
        (fun e he' => hd.adj z hz.2 _ (hv (he e he').1) _ (hv (he e he').2.1) (he e he').2.2) v
  have ht := hc z hz U (fun e he i => hav _ ((hm e he).2.1 i)) (fun e he =>
    ⟨(hm e he).1,(hm e he).2.2,
      hd.spd _ (hv ((hm e he).2.1 0)) _ (hv ((hm e he).2.1 1)),hg _⟩) _ hdeg
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := h.two; omega)
  have hn' := zero_lt_one.trans_le hn
  have hq : 0 < charge N := inv_pos.mpr hn'
  have hlo : ∀ a : ℝ, -1 ≤ a → (N:ℝ)⁻¹ ≤ (N:ℝ)^a :=
    fun a ha => by rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hn ha
  have hr : (N:ℝ)⁻¹ ≤ scTau N := hlo _ (by norm_num [eta])
  have hz' := (hlo (-F.E.β) (by linarith [h.env.beta.2])).trans hz.1
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn' _
  have hu : (U.card:ℝ) ≤ (N:ℝ)^2 := by
    exact_mod_cast (by simpa only [Fintype.card_fun,Fintype.card_fin] using
      Finset.card_le_univ U : U.card ≤ N^2)
  refine heq.le.trans ((mul_le_mul_of_nonneg_left ht (div_nonneg hq.le (sq_nonneg _))).trans ?_)
  refine le_trans ?_ (arr_ext_arith hn hr hz' hR hs hA hC hX)
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hu (by positivity))
    le_rfl) (div_nonneg hq.le (sq_nonneg _))

theorem out_o_hat_pairs {N : ℕ} {P : Prof} {Bs : ℕ → ℝ} {T pad Cf cf : ℝ}
    (F : Pred) (L : Restart N) (Z : Config N) (y : Fin N → Fin N → ℝ → Pos) (S : Finset (Fin N))
    (κ z A C X : ℝ) (hz : z ∈ Icc (F.E.ε N) (scRho N))
    (hd : OutOHatData F L Z y κ A S) (h : F.Setup (L.I.from' false) P Bs T pad Cf cf N)
    (ho : ∃ B, L.Ok F B) (hκ : 0 ≤ κ) (hρ : κ*scRho N ≤ scRf N)
    (hA : 0 < A) (hC : 0 < C) (hX : 0 < X)
    (J O : Finset (Fin N)) (g : (Fin 2 → Phase) → ℝ)
    (hc : out_o_hat_Test F L false Z y J O κ C g ((N:ℝ)^2*(X*(scTau N^3*scRf N^2*L.sq))))
    (hg : ∀ w, g w ≤ (N:ℝ)^6) (V : Finset (Fin N)) (hv : V ⊆ S)
    (hav : ∀ i ∈ V, i ∉ O ∧ i ∉ J) :
    (∑ i ∈ V, ∑ j ∈ V.erase i,
      Ww F L false Z y κ z (Icc L.I.b L.T') i j *
        g (fun d => Z (![i,j] d))) ≤
      (1+C*X*(2*(A+1))) * (N*scTau N^3*L.sq) := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by have := h.two; omega)
  have hq : 0 < charge N := inv_pos.mpr hn'
  have hs : charge N ≤ L.sq := by
    refine (Real.sqrt_sq hq.le).symm.le.trans ?_
    rw [Restart.sq]
    apply Real.sqrt_le_sqrt
    rw [sq]
    exact mul_le_mul_of_nonneg_left (arr_ext_scales L h.two ho).1 hq.le
  exact out_o_hat_pairs_gen F L Z y S κ z A C X hz hd h ho hκ hρ hA hC hX L.sq hs J O g hc hg V hv hav

end ChaosF.Proofs
