import HaslerNoncubeWitness
import HaslerPowerResidue
import HaslerCubeExclusion

namespace HaslerCubeOddPart

/-- On this family the quartic has a cube root of two before any
multiplicative-order tests are imposed. No obstructed primitive binary
norm can therefore divide the quartic. -/
theorem avoids {k a m : ℕ} (hk : 1<k) (hf : k=2^a*m^3) (ha : ¬3∣a) :
    (∃ X : ℕ, X^3≡2 [MOD k^4-1]) ∧
    ∀ b c : ℕ, b.Coprime c →
      HaslerEisensteinResidues.residue b c ∈ HaslerEisensteinResidues.obstructed →
      ¬HaslerBinaryCubic.N b c ∣ k^4-1 := by
  have hc : (4*a).Coprime 3 := Nat.coprime_comm.mp
    (Nat.prime_three.coprime_iff_not_dvd.mpr (fun h =>
      (Nat.prime_three.dvd_mul.mp h).elim (by decide : ¬3∣4) ha))
  obtain ⟨X,hX⟩ := HaslerPowerResidue.quartic_root hk hf hc
  refine ⟨⟨X,hX⟩,?_⟩
  intro b c hbc hclass hd
  obtain ⟨q,_,hq,hn,_⟩ := HaslerNoncubeWitness.twelve_classes hbc hclass
  have hr := hX.of_dvd (hq.trans hd)
  exact hn ⟨(X:ZMod q),by simpa only [Nat.cast_pow,Nat.cast_ofNat] using
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hr⟩

/-- For any H2 candidate with cubical odd part, the dyadic exponent
already avoids multiples of three and the genuine cubic nonresidue
criterion vanishes at every divisor of the quartic. -/
theorem h2 {k a m t : ℕ} (hk : 1<k) (h4 : 4∣k) (hf : k=2^a*m^3)
    (hd : orderOf (2:ZMod (k-1))=2^t) (hplus : orderOf (2:ZMod (k+1))∣k) :
    ¬3∣a ∧ ∃ X : ℕ, ∀ d : ℕ, d∣k^4-1 → X^3≡2 [MOD d] := by
  have hnot := HaslerCubeExclusion.h2 hk h4 hd hplus
  have ha : ¬3∣a := by
    rintro ⟨j,hj⟩
    apply hnot
    exact ⟨2^j*m,by rw [hf,hj,mul_pow,mul_comm 3 j,pow_mul]⟩
  obtain ⟨⟨X,hX⟩,_⟩ := avoids hk hf ha
  exact ⟨ha,X,fun _ ht => hX.of_dvd ht⟩

end HaslerCubeOddPart
#print axioms HaslerCubeOddPart.avoids
#print axioms HaslerCubeOddPart.h2