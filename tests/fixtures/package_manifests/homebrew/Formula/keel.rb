class Keel < Formula
  desc "GC-first, 5-axis orthogonal programming language with a zero-OCaml self-hosted compiler"
  homepage "https://keellang.github.io"
  version "1.0.0"
  license :cannot_represent # LicenseRef-MITNC-1.0 (MIT + NO CLAUDE License)

  on_macos do
    on_arm do
      url "https://github.com/keellang/keel/releases/download/v#{version}/keel-#{version}-aarch64-apple-darwin.tar.gz"
      sha256 "17c4cf5b447c03a7bfe31bfcaf94b79e5f6f00995101626e22b9023447301e76"
    end
  end

  on_linux do
    on_intel do
      url "https://github.com/keellang/keel/releases/download/v#{version}/keel-#{version}-x86_64-unknown-linux-gnu.tar.gz"
      sha256 "dee18499d5599514d1f37c1e37f573c965fdf40c0665dfc4317452fcba8d3aa0"
      depends_on "llvm"
    end
  end

  def install
    libexec.install "bin", "runtime", "std"
    chmod 0755, libexec/"bin/keel"
    bin.write_exec_script libexec/"bin/keel"
    doc.install "README.md", "CHANGELOG.md", "LICENSE"
  end

  test do
    assert_match "keel #{version}", shell_output("#{bin}/keel --version")
    system bin/"keel", "new", "hello"
    cd "hello" do
      output = shell_output("#{bin}/keel run --eval")
      assert_match "hello from hello", output
    end
  end
end
