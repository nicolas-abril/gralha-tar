# walks_end (LAWS tar_dies/tar_check) excludes proof/crd.bend's world: its
# directory P names itself, so the walk below P never ends.
import Base
import ../small.bend as Sm
import ./crd.bend as D

def NOT_END() -> {Sm.walks_end(D.w()) == False{} : Bool}:
  {==}
