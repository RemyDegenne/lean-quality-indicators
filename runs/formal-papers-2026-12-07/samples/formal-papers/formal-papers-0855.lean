public section

namespace Papers.arxiv_2202_00250

open Cslib Cslib.Crypto Cslib.Crypto.Protocols

theorem cloudStoragePKE_keyGen {SPK SSK SCT : Type} (G : AHEEGroup)
    (keySampler : ProbComp (Fin G.p)) (coinSampler : ProbComp (ℕ × ℕ))
    (server : PKE SPK SSK (ZMod G.p × ZMod G.p) SCT) :
    (cloudStoragePKE G keySampler coinSampler server).keyGen =
      (do
        let aheeKeys ← (G.explicitCoinPKE keySampler coinSampler).toPKE.keyGen
        let serverKeys ← server.keyGen
        return ((aheeKeys.1, serverKeys.1), (aheeKeys.2, serverKeys.2))) := rfl

end Papers.arxiv_2202_00250
end
