# bridge-cli, layer 1: tar's command line as tar_cli spells it (Wo.c_args,
# Wo.x_args: the names typed, Wo.typed / Wo.typed_all). The args parsed
# (PC0, PC, PX: from the phase-1 proof/cli.bend) and the first step of a
# run from SArgs: tar c of the typed names into path_out(typed f) at the
# level (CS), tar x's probe of "." with the typed file (XS). For f = "-"
# the typed name is "-" (TD), so tar c writes to the standard output (CSD)
# and tar x reads the standard input (XSD).
import Base
import ../core.bend as Tar
import ../world.bend as Wo

def AL(xs: List<&2, String>) -> {Tar.args_list(Tar.strs(xs)) == xs : List<&2, String>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, t}:
      Equal.cong(List<&2, String>, List<&2, String>, l => Con{h, l}, Tar.args_list(Tar.strs(t)), t, AL(t))

def CF(z: Bool, v: Bool, k: Nat) -> String:
  String.append("-c", String.append(Wo.zs(z), String.append(Wo.vs(v), String.append(Wo.ds(k), "f"))))

def XF(z: Bool, v: Bool) -> String:
  String.append("-x", String.append(Wo.zs(z), String.append(Wo.vs(v), "f")))

# -c[z][v][0-9]f F, then the names
def PC0(z: Bool, v: Bool, k: Nat, +f: String, +ms: List<&2, String>) -> {Tar.parse(Con{CF(z, v, k), Con{f, ms}}) == (Tar.Opts{1, z, v, f, Wo.lvl(k)}, ms) : Tar.Opts & List<&2, String>}:
  match z:
    case True{}:
      match v:
        case True{}:
          match k:
            case 0n:
              {==}
            case 1n+k1:
              match k1:
                case 0n:
                  {==}
                case 1n+k2:
                  match k2:
                    case 0n:
                      {==}
                    case 1n+k3:
                      match k3:
                        case 0n:
                          {==}
                        case 1n+k4:
                          match k4:
                            case 0n:
                              {==}
                            case 1n+k5:
                              match k5:
                                case 0n:
                                  {==}
                                case 1n+k6:
                                  match k6:
                                    case 0n:
                                      {==}
                                    case 1n+k7:
                                      match k7:
                                        case 0n:
                                          {==}
                                        case 1n+k8:
                                          match k8:
                                            case 0n:
                                              {==}
                                            case 1n+k9:
                                              match k9:
                                                case 0n:
                                                  {==}
                                                case 1n+k10:
                                                  {==}
        case False{}:
          match k:
            case 0n:
              {==}
            case 1n+k1:
              match k1:
                case 0n:
                  {==}
                case 1n+k2:
                  match k2:
                    case 0n:
                      {==}
                    case 1n+k3:
                      match k3:
                        case 0n:
                          {==}
                        case 1n+k4:
                          match k4:
                            case 0n:
                              {==}
                            case 1n+k5:
                              match k5:
                                case 0n:
                                  {==}
                                case 1n+k6:
                                  match k6:
                                    case 0n:
                                      {==}
                                    case 1n+k7:
                                      match k7:
                                        case 0n:
                                          {==}
                                        case 1n+k8:
                                          match k8:
                                            case 0n:
                                              {==}
                                            case 1n+k9:
                                              match k9:
                                                case 0n:
                                                  {==}
                                                case 1n+k10:
                                                  {==}
    case False{}:
      match v:
        case True{}:
          match k:
            case 0n:
              {==}
            case 1n+k1:
              match k1:
                case 0n:
                  {==}
                case 1n+k2:
                  match k2:
                    case 0n:
                      {==}
                    case 1n+k3:
                      match k3:
                        case 0n:
                          {==}
                        case 1n+k4:
                          match k4:
                            case 0n:
                              {==}
                            case 1n+k5:
                              match k5:
                                case 0n:
                                  {==}
                                case 1n+k6:
                                  match k6:
                                    case 0n:
                                      {==}
                                    case 1n+k7:
                                      match k7:
                                        case 0n:
                                          {==}
                                        case 1n+k8:
                                          match k8:
                                            case 0n:
                                              {==}
                                            case 1n+k9:
                                              match k9:
                                                case 0n:
                                                  {==}
                                                case 1n+k10:
                                                  {==}
        case False{}:
          match k:
            case 0n:
              {==}
            case 1n+k1:
              match k1:
                case 0n:
                  {==}
                case 1n+k2:
                  match k2:
                    case 0n:
                      {==}
                    case 1n+k3:
                      match k3:
                        case 0n:
                          {==}
                        case 1n+k4:
                          match k4:
                            case 0n:
                              {==}
                            case 1n+k5:
                              match k5:
                                case 0n:
                                  {==}
                                case 1n+k6:
                                  match k6:
                                    case 0n:
                                      {==}
                                    case 1n+k7:
                                      match k7:
                                        case 0n:
                                          {==}
                                        case 1n+k8:
                                          match k8:
                                            case 0n:
                                              {==}
                                            case 1n+k9:
                                              match k9:
                                                case 0n:
                                                  {==}
                                                case 1n+k10:
                                                  {==}

def PC(z: Bool, v: Bool, k: Nat, +f: String, +ns: List<&2, String>) -> {Tar.parse(Tar.args_list(Con{CF(z, v, k), Con{f, Tar.strs(ns)}})) == (Tar.Opts{1, z, v, f, Wo.lvl(k)}, ns) : Tar.Opts & List<&2, String>}:
  %AL(ns) : {Tar.parse(Con{CF(z, v, k), Con{f, Tar.args_list(Tar.strs(ns))}}) == (Tar.Opts{1, z, v, f, Wo.lvl(k)}, _) : Tar.Opts & List<&2, String>}
  PC0(z, v, k, f, Tar.args_list(Tar.strs(ns)))

# -x[z][v]f F
def PX(z: Bool, v: Bool, +f: String) -> {Tar.parse(Tar.args_list(Con{XF(z, v), Con{f, []}})) == (Tar.Opts{2, z, v, f, 6}, []) : Tar.Opts & List<&2, String>}:
  match z:
    case True{}:
      match v:
        case True{}:
          {==}
        case False{}:
          {==}
    case False{}:
      match v:
        case True{}:
          {==}
        case False{}:
          {==}

# the run's first step from the args: tar c of the typed names into
# path_out(typed f), at the level, verbose or not
def CS(z: Bool, v: Bool, k: Nat, +f: String, +ns: List<&2, String>) -> {Tar.step(Tar.SArgs{}, Tar.AArgs{Tar.strs(Wo.c_args(z, v, k, f, ns))}) == Tar.create_start(Wo.typed_all(ns), z, v, Tar.path_out(Wo.typed(f)), Wo.lvl(k)) : Tar.Go}:
  %Equal.sym(Tar.Opts & List<&2, String>, Tar.parse(Tar.args_list(Con{CF(z, v, k), Con{Wo.typed(f), Tar.strs(Wo.typed_all(ns))}})), (Tar.Opts{1, z, v, Wo.typed(f), Wo.lvl(k)}, Wo.typed_all(ns)), PC(z, v, k, Wo.typed(f), Wo.typed_all(ns))) : {Tar.start(_) == Tar.create_start(Wo.typed_all(ns), z, v, Tar.path_out(Wo.typed(f)), Wo.lvl(k)) : Tar.Go}
  {==}

# tar x's first step: the probe of "." with the typed file
def XS(z: Bool, v: Bool, +f: String) -> {Tar.step(Tar.SArgs{}, Tar.AArgs{Tar.strs(Wo.x_args(z, v, f))}) == Tar.Go{Tar.QOpenAt{4294967295, ".", 33, 0}, Tar.SXChk{z, v, Wo.typed(f)}} : Tar.Go}:
  %Equal.sym(Tar.Opts & List<&2, String>, Tar.parse(Tar.args_list(Con{XF(z, v), Con{Wo.typed(f), []}})), (Tar.Opts{2, z, v, Wo.typed(f), 6}, []), PX(z, v, Wo.typed(f))) : {Tar.start(_) == Tar.Go{Tar.QOpenAt{4294967295, ".", 33, 0}, Tar.SXChk{z, v, Wo.typed(f)}} : Tar.Go}
  {==}

# "-" typed is "-"
def TD() -> {Wo.typed("-") == "-" : String}:
  {==}

# tar c of "-": the standard output
def CSD(z: Bool, v: Bool, k: Nat, +ns: List<&2, String>) -> {Tar.step(Tar.SArgs{}, Tar.AArgs{Tar.strs(Wo.c_args(z, v, k, "-", ns))}) == Tar.create_start(Wo.typed_all(ns), z, v, "/dev/stdout", Wo.lvl(k)) : Tar.Go}:
  CS(z, v, k, "-", ns)

# tar x of "-": the standard input
def XSD(z: Bool, v: Bool) -> {Tar.step(Tar.SArgs{}, Tar.AArgs{Tar.strs(Wo.x_args(z, v, "-"))}) == Tar.Go{Tar.QOpenAt{4294967295, ".", 33, 0}, Tar.SXChk{z, v, "-"}} : Tar.Go}:
  XS(z, v, "-")
