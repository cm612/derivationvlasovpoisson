module

public import ChaosF.Section7.Proofs.HatPropPartnerPairIndex
public import ChaosF.Section7.Proofs.HatPropPartnerTripleIndex
public import ChaosF.Section7.Proofs.HatPropPartnerSplit
public import ChaosF.Section7.Proofs.HatPropPartnerBound
public import ChaosF.Section7.Proofs.HatPropPartnerDegree
public import ChaosF.Section7.Proofs.HatPropPartnerPairDegree
public import ChaosF.Section7.Proofs.ArrDirectScale

/-! # Exact deterministic partner assembly for an arbitrary predictor -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical

/-- The light part needs only the two-label estimate; the heavy part needs
its three-label version. The graph in the degree estimate is the hatted
coarse graph, whereas the prices and matrix entries are all evaluated on
the reconstructed array. -/
theorem w2_hat_partner_reduce {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    (Z Zc : Config N) (y : Fin N → Fin N → ℝ → Pos) (S₀ S S' : Finset (Fin N))
    (κ z A B C D X Cstar : ℝ) (hz : z ∈ Icc (F.E.ε N) (scRho N))
    (hτ : 0 < scTau N) (hτ₁ : scTau N ≤ 1)
    (hSS : S ⊆ S') (hC : F.Coarse (L.I.from' b) Zc 20 A S')
    (hadj : ∀ i ∈ S, ∀ j ∈ S, Fine F L b Z y κ z (Icc L.I.b L.T') i j →
      (F.cgraph (L.I.from' b) Zc 20).Adj i j)
    (hB : ∀ i ∈ S, ∑ k ∈ S.erase i, min 1 (Tw F L b Z (Icc F.α F.θ) i k / scTau N^2) ≤ B)
    (hp : ∀ i j, 0 ≤ bn F L b Z S₀ i j)
    (hPair : w2_hat_PartnerBound F L b Z y κ C S (n:=0) (fun _ => 1) 1)
    (hTri : w2_hat_PartnerBound F L b Z y κ D S (n:=1)
      (fun w => min 1 (coarseB F N (L.I.from' b) (w 0) (w 2))) (X*scTau N^2))
    (hAstar : A ∈ Ioc 0 Cstar) (hBstar : B ∈ Ioc 0 Cstar)
    (hCstar : C ∈ Ioc 0 Cstar) (hDstar : D ∈ Ioc 0 Cstar) (hXstar : X ∈ Ioc 0 Cstar) :
    (∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => scRdir N ≤ L.I.pr F.E b (Z i) (Z j)),
      Ww F L b Z y κ z (Icc L.I.b L.T') i j * bn F L b Z S₀ i j *
        ∑ k ∈ (S.erase i).erase j, Tw F L b Z (Icc F.α F.θ) i k) ≤
      (14*(1+Cstar)^4)*scTau N^2 := by
  let U := w2_hat_part_pair_set F L b Z y S₀ S κ z
  let W := Tw F L b Z (Icc F.α F.θ)
  let H (i k : Fin N) := scTau N^2 ≤ W i k
  let V := w2_hat_part_set F L b Z y S₀ S κ z H
  have hU (e : Fin 2 → Fin N) (he : e ∈ U) :=
    (Finset.mem_filter.mp he).2
  have hV (e : Fin 3 → Fin N) (he : e ∈ V) :=
    (Finset.mem_filter.mp he).2
  have hUdeg (v) : (U.filter fun e => ∃ i, e i=v).card ≤ 2*⌈A⌉₊ := by
    simpa using w2_hat_part_pair_degree F L b Z Zc y κ z A 0 S S' hSS (by simpa using hC) U
      (fun e he => ⟨(hU e he).2.1 0,(hU e he).2.1 1,(hU e he).2.2.1⟩) (fun i hi j hj hf =>
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hadj i hi j hj hf).reachable⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hadj i hi j hj hf).symm.reachable⟩⟩) v
  have hVdeg (v) : (V.filter fun e => ∃ i, e i=v).card ≤ 3*(⌈A⌉₊+⌈B⌉₊)^2 := by
    exact w2_hat_part_degree F L b Z y S κ A B z hz hτ Zc S' hSS hC hadj hB V
      (fun e he => ⟨(hV e he).2.1,(hV e he).2.2.1,
        fun h => (by decide : (0:Fin 3) ≠ 2) ((hV e he).1 h),(hV e he).2.2.2.2.2⟩) v
  have hlight :
      (∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => scRdir N ≤ L.I.pr F.E b (Z i) (Z j)),
        Ww F L b Z y κ z (Icc L.I.b L.T') i j * bn F L b Z S₀ i j) ≤
        C*((2*⌈A⌉₊:ℕ):ℝ) := by
    rw [w2_hat_part_pair_index]
    have h₁ : (1 : ℝ) ∈ Icc (scTau N^2) 1 := ⟨pow_le_one₀ hτ.le hτ₁,le_rfl⟩
    have h := hPair z hz U (fun e he => by
      obtain ⟨hi,hs,hf,hn,hr⟩ := hU e he
      exact ⟨hi,hs,hf,⟨hr,hn.2.2.2⟩,h₁⟩) (2*⌈A⌉₊) hUdeg
    simpa only [U,mul_one] using h
  have hheavy :
      (∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => scRdir N ≤ L.I.pr F.E b (Z i) (Z j)),
        Ww F L b Z y κ z (Icc L.I.b L.T') i j * bn F L b Z S₀ i j *
        ∑ k ∈ ((S.erase i).erase j).filter (H i), W i k) ≤
        D*(X*scTau N^2)*((3*(⌈A⌉₊+⌈B⌉₊)^2:ℕ):ℝ) := by
    rw [w2_hat_part_index F L b Z y S₀ S κ z H W]
    apply hTri z hz V ?_ _ hVdeg
    intro e he
    obtain ⟨hi,hs,hf,hn,hr,hh⟩ := hV e he
    exact ⟨hi,hs,hf,⟨hr,hn.2.2.2⟩,⟨hh,min_le_left _ _⟩⟩
  refine (w2_hat_part_split F L b Z y S₀ S κ z B hτ hB hp).trans
    ((add_le_add (mul_le_mul_of_nonneg_right hlight (mul_nonneg hBstar.1.le (sq_nonneg _))) hheavy).trans ?_)
  exact arr_direct_scale hAstar hBstar hCstar hDstar hXstar

end ChaosF.Proofs
