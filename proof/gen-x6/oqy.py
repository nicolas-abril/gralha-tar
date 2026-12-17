# os: Tar.Oq (not Data) -> +ko: U32 with the oracle Tar.OqY{ko}
import re
def oqy(t):
    t = t.replace("+os: Tar.Oq", "+ko: U32").replace("-os: Tar.Oq", "+ko: U32")
    t = t.replace("Tar.Mw{os,", "Tar.Mw{Tar.OqY{ko},")
    t = t.replace("}, os, M.Ps{", "}, Tar.OqY{ko}, M.Ps{")
    t = t.replace("Tar.afd(), os, M.Ps{", "Tar.afd(), Tar.OqY{ko}, M.Ps{")
    t = t.replace("G10.OPX(B, os, W, fds, os,", "G10.OPX(B, W, fds, Tar.OqY{ko},")
    t = t.replace("hF, os, inp", "hF, Tar.OqY{ko}, inp")
    t = re.sub(r"\bos\b", "ko", t)
    return t
