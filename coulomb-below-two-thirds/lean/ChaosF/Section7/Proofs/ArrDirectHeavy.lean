module

public import ChaosF.Section7.Proofs.ArrDirectBound
public import ChaosF.Section7.Proofs.ArrDirectIndex
public import ChaosF.Section7.Proofs.ArrLightDegree

/-! # The heavy part of the direct-pair sum -/

@[expose] public section
namespace ChaosF.Proofs

open Set S6 S7 Classical

theorem arr_direct_heavy {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N)
    (S₀ S : Finset (Fin N)) (κ z A B C M : ℝ) (hz : z ∈ Icc (F.E.ε N) (scRho N))
    (ht : 0 < scTau N) (hd : arr_TubeData F L b Z κ A S)
    (hB : ∀ i ∈ S, ∑ k ∈ S.erase i, min 1 (Tw F L b Z (Icc F.α F.θ) i k / scTau N^2) ≤ B)
    (hc : arr_DBound F L b Z κ C S (n:=1)
      (fun w => min 1 (coarseB F N (L.I.from' b) (w 0) (w 2))) M) :
    (∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => scRdir N ≤ L.I.pr F.E b (Z i) (Z j)),
      Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j * bn F L b Z S₀ i j *
        ∑ k ∈ ((S.erase i).erase j).filter
          (fun k => scTau N^2 ≤ Tw F L b Z (Icc F.α F.θ) i k), Tw F L b Z (Icc F.α F.θ) i k) ≤
      C*M*((3*(⌈A⌉₊+⌈B⌉₊)^2:ℕ):ℝ) := by
  let X := Tw F L b Z (Icc F.α F.θ)
  let H (i k : Fin N) := scTau N^2 ≤ X i k
  let U := arr_direct_set F L b Z S₀ S κ z H
  have hU (e : Fin 3 → Fin N) (he : e ∈ U) :
      Function.Injective e ∧ (∀ i, e i ∈ S) ∧
        Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') (e 0) (e 1) ∧
        S7.Ne F L b Z S₀ (e 0) (e 1) ∧
        scRdir N ≤ L.I.pr F.E b (Z (e 0)) (Z (e 1)) ∧ H (e 0) (e 2) := by
    exact (Finset.mem_filter.mp he).2
  have hdeg : ∀ v, (U.filter fun e => ∃ i, e i = v).card ≤ 3*(⌈A⌉₊+⌈B⌉₊)^2 := by
    apply arr_light_degree F L b Z S κ A B z hz ht hd hB U
    intro e he
    obtain ⟨hinj, hm, hf, _, _, hx⟩ := hU e he
    exact ⟨hm, hf, fun h => (by decide : (0:Fin 3) ≠ 2) (hinj h), hx⟩
  rw [arr_direct_index F L b Z S₀ S κ z H X]
  apply hc z hz U ?_ _ hdeg
  intro e he
  obtain ⟨hinj, hm, hf, hn, hr, hx⟩ := hU e he
  exact ⟨hinj, hm, hf, ⟨hr, hn.2.2.2⟩, ⟨hx, min_le_left _ _⟩⟩

end ChaosF.Proofs
